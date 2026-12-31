const path=require('node:path'), fs=require('node:fs'), {pathToFileURL}=require('node:url');
const {chromium}=require('playwright'),assert=require('node:assert/strict');
const root=__dirname;
(async()=>{
 const browser=await chromium.launch({executablePath:process.env.CHROME_PATH||'C:/Program Files/Google/Chrome/Application/chrome.exe',args:['--disable-background-networking'],headless:true});
 const errors=[],outside=[],results=[];
 try{
  for(const width of [1366,375,320]){
   const page=await browser.newPage({viewport:{width,height:850},acceptDownloads:true});
   page.on('pageerror',e=>errors.push(String(e)));page.on('request',r=>{if(!r.url().startsWith('file:'))outside.push(r.url())});
   await page.route(/^https?:/,r=>r.abort());
   await page.goto(pathToFileURL(path.join(root,'plan.html')).href);
   const sizes=[];
   for(const k of ['many','clean','star','short']){
    await page.click('[data-case='+k+']');
    const row=await page.evaluate(()=>({cost:Number(document.querySelector('#stats b').textContent),
     actual:doc.edges.reduce((s,v)=>s+v[2],0),number:Number(document.querySelectorAll('#stats b')[2].textContent),
     enough:!!document.querySelector('.ok'),width:document.documentElement.scrollWidth,
     circles:document.querySelectorAll('svg circle').length}));
    assert(row.width<=width+1);assert.equal(row.enough,k==='many'||k==='clean');
    assert.equal(row.circles,k==='star'?5:8);
    sizes.push([row.cost,row.actual,row.number])
   }
   await page.click('[data-case=many]');
   const ev=page.waitForEvent('download');await page.click('#download');const download=await ev;
   const out=JSON.parse(fs.readFileSync(await download.path(),'utf8')), ref=JSON.parse(fs.readFileSync(path.join(root,'robust.json'),'utf8'));
   assert.deepEqual(out.edges,ref.edges);
   await page.fill('#z','20');assert(await page.isHidden('#result'));
   await page.fill('#z','0');assert(await page.isVisible('#result'));
   const count=await page.evaluate(()=>{
    let cnt=0;
    for(let n=2;n<=9;n++)for(let z=0;z<=n-2;z++)for(let d=1;d<=2*(n-z-1)+2;d++){
      const b=(d-1)%2,e=Math.floor((d-1)/2);
      const {cost}=count(n,z,b,e);
      for(const mode of ['best','short']){
        const edges=make(n,z,b,e,mode);
        const {min}=worst(n,z,edges);
        const t=edges.reduce((a,r)=>a+r[2],0);
        if(min!==d-(mode==='short')||t!==cost-(mode==='short'))throw Error(JSON.stringify({n,z,d,cost,mode,min,t}));
        cnt++;
      }
    }
    return cnt;
   });
   results.push({width,sizes,count});
   await page.close()
  }
  assert.deepEqual(errors,[]);assert.deepEqual(outside,[]);
  console.log(JSON.stringify({results,errors,outside},null,2));
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
