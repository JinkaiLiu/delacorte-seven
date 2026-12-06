import { strict as assert } from "node:assert";

/** Integer certificate for the 7×7 square, checked directly against the gcd score. */
const n=7;
const cells=Array.from({length:49},(_,c)=>[Math.floor(c/n)-3,c%n-3] as const);
const gcd=(a:number,b:number):number=>b===0?a:gcd(b,a%b);
const phi=(d:number)=>Array.from({length:d},(_,i)=>i+1).filter(i=>gcd(i,d)===1).length;
const radii=cells.map(([x,y])=>x*x+y*y);
const levels=[...new Set(radii)].sort((a,b)=>a-b);
const price=[0,0,0,64,104,280,348,422,739,1481];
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
const divisors=[13,15,16,17,18,19,20,21,22,23];
const used=new Set<number>();
const deductions:number[]=[];
for(const d of divisors){
  const labels=indices.map(i=>i+1).filter(i=>i%d===0);
  for(const i of labels){assert(!used.has(i));used.add(i);}
  let best=Infinity;
  function visit(chosen:number[],x:number,y:number,debit:number):void{
    if(chosen.length===labels.length){best=Math.min(best,debit+phi(d)*(x*x+y*y));return;}
    for(const c of indices)if(!chosen.includes(c)){
      const [r,s]=cells[c];
      visit([...chosen,c],x+r,y+s,debit+slack(labels[chosen.length],c));
    }
  }
  visit([],0,0,0);
  deductions.push(best);
}
const bound=base+total-deductions.reduce((a,b)=>a+b,0);
const witness=[23,19,15,38,14,17,41,43,34,37,10,48,26,11,31,24,1,28,16,22,9,8,2,40,0,46,6,7,13,12,36,42,30,3,21,29,45,33,4,18,25,44,35,20,5,32,27,39,47].map(i=>i+1);
assert.deepEqual(witness.slice().sort((a,b)=>a-b),indices.map(i=>i+1));
let score=0;
for(let i=0;i<49;i++)for(let j=0;j<i;j++){
  const dx=cells[i][0]-cells[j][0],dy=cells[i][1]-cells[j][1];
  score+=gcd(witness[i],witness[j])*(dx*dx+dy*dy);
}
assert.deepEqual(deductions,[4,16,16,8,6,8,0,35,7,22]);
assert.equal(score,57192);assert.equal(bound,57286);
console.log(JSON.stringify({base,total,divisors,deductions,raw,bound,score,gap:bound-score}));

