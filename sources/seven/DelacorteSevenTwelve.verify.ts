import { strict as assert } from "node:assert";

/** Integer certificate for the 7×7 square, checked directly against the gcd score. */
const n=7;
const cells=Array.from({length:49},(_,c)=>[Math.floor(c/n)-3,c%n-3] as const);
const gcd=(a:number,b:number):number=>b===0?a:gcd(b,a%b);
const phi=(d:number)=>Array.from({length:d},(_,i)=>i+1).filter(i=>gcd(i,d)===1).length;
const radii=cells.map(([x,y])=>x*x+y*y);
const levels=[...new Set(radii)].sort((a,b)=>a-b);
const price=[0,0,0,64,106,280,348,422,739,1481];
const indices=Array.from({length:49},(_,i)=>i);
const weights=indices.map(i=>Array.from({length:23},(_,j)=>j+2).filter(d=>(i+1)%d===0)
  .reduce((sum,d)=>sum+phi(d)*Math.floor(49/d),0));
const row=weights.map(w=>Math.max(...levels.map((r,i)=>w*r-price[i])));
const col=radii.map(r=>price[levels.indexOf(r)]);
const slack=(label:number,cell:number)=>row[label-1]+col[cell]-weights[label-1]*radii[cell];
assert(indices.every(i=>indices.every(c=>slack(i+1,c)>=0)));
const base=49*radii.reduce((a,b)=>a+b,0);
const total=row.reduce((a,b)=>a+b,0)+col.reduce((a,b)=>a+b,0);
const raw=base+weights.slice().sort((a,b)=>a-b).reduce((sum,w,i)=>sum+w*radii.slice().sort((a,b)=>a-b)[i],0);
assert.equal(raw,57400);
// Minimum joint charge for 12, 18, 24, keeping the already counted row 36 exactly once.
const vecKey=(x:number,y:number)=>(x+6)*13+y+6;
type Choice={cost:number,settings:number[]};
const pair24=new Map<number,Choice>(), other18=new Map<number,Choice>();
function improve(table:Map<number,Choice>,key:number,cost:number,settings:number[]):void{
  const prev=table.get(key);
  if(!prev||cost<prev.cost)table.set(key,{cost,settings});
}
for(const a of indices)for(const b of indices){
  const [x,y]=cells[a],[xx,yy]=cells[b];
  const u=x+xx,v=y+yy, key=vecKey(u,v);
  improve(pair24,key,8*(u*u+v*v),[a,b]);
  improve(other18,a,slack(36,a)+slack(18,b)+6*(u*u+v*v),[a,b]);
}
let blockMin=Infinity,blockCells:number[]=[];
for(const [key,pair] of pair24)for(const [ix,r] of other18)for(const j of indices){
  const x=Math.floor(key/13)-6+cells[ix][0]+cells[j][0], y=key%13-6+cells[ix][1]+cells[j][1];
  const cost=pair.cost+r.cost+slack(12,j)+4*(x*x+y*y);
  if(cost<blockMin){blockMin=cost;blockCells=[j,...r.settings,...pair.settings];}
}
assert.equal(blockMin,10);
const witness=[1,48,7,2,46];
assert.equal(new Set(witness).size,witness.length);
const sumNorm=(s:number[])=>{
  const [x,y]=s.reduce(([a,b],c)=>[a+cells[c][0],b+cells[c][1]],[0,0]);
  return x*x+y*y;
};
const [c12,c36,c18,c24,c48]=witness;
const actual=slack(12,c12)+slack(36,c36)+slack(18,c18)+4*sumNorm([c12,c36,c24,c48])+
  6*sumNorm([c18,c36])+8*sumNorm([c24,c48]);
assert.equal(actual,10);
console.log(JSON.stringify({labels:[12,36,18,24,48],blockMin,relaxedWitness:blockCells,injectiveWitness:witness,actual,certified:10}));

