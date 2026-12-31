const path=require("node:path"),{pathToFileURL}=require("node:url"),assert=require("node:assert/strict");
const {chromium}=require("playwright");
const url=pathToFileURL(path.resolve(__dirname,"index.html")).href;
(async()=>{
 const browser=await chromium.launch({executablePath:process.env.CHROME_PATH||"C:/Program Files/Google/Chrome/Application/chrome.exe",headless:true,args:["--disable-background-networking"]});
 const report={widths:[1366,375,320],margins:0,presets:0,errors:[],external:[]};
 try{
 for(const width of report.widths){
  const p=await browser.newPage({viewport:{width,height:900}});p.setDefaultTimeout(6000);
  p.on('pageerror',e=>report.errors.push(e.message));await p.route('**/*',r=>{if(r.request().url().startsWith("file:"))return r.continue();report.external.push(r.request().url());return r.abort()});
  await p.goto(url);
  for(const [key,C,P,F,short] of [['p',3,6,9,4],['six',1,1,1,6],['eight',1,1,1,8],['regular',4,7,9,4],['corner',0,1,1,4],['dear',1,1,3,4],['certain',0,0,0,0]]){
   await p.selectOption('#preset',key);
   const state=await p.evaluate(()=>[d.C,d.P,d.F,count(d.delta),document.documentElement.scrollWidth]);
   assert.deepEqual(state,[C,P,F,short,width],key+' '+state);
   for(let action of ['C','P','F'])await p.locator('button[data-show='+action+']').click();
   await p.click('#target');
   assert.ok((await p.innerText('#detailTitle')).includes('翻转'));
   await p.click('#back');report.presets++;
  }
  await p.selectOption('#preset','p');
  for(const [e,s,d] of [[0,0,9],[0,1,10],[1,0,15],[1,1,16],[2,0,-1]]){
    await p.selectOption('#errors',String(e));await p.selectOption('#missing',String(s));
    if(d<0)assert.equal(await p.isDisabled('#draw'),true);
    else {await p.click('#draw');assert.equal(await p.locator('#left .cycle').count(),d)}
    report.reliable=(report.reliable||0)+1
  }
  await p.selectOption('#errors','0');
  await p.click('[data-action=lock]');await p.locator('#left button').first().click();
  assert.equal(await p.locator('#left .lock').count(),1);
  await p.click('#clear');assert.equal(await p.locator('#left .lock').count(),0);
  await p.click('[data-action=price]');await p.fill('#price','23');await p.locator('#left button').first().click();
  assert.equal(await p.evaluate(()=>price[0]),23);
  await p.click('[data-action=bit]');await p.locator('#left button').first().click();
  assert.equal(await p.evaluate(()=>x&1),0);
  await p.fill('#n','10');assert.ok((await p.innerText('#formula')).includes('P = 45'));
  if(width==1366){
   report.margins=await p.evaluate(()=>{
    let hits=0;n=3;price=Array(9).fill(1);
    for(let w=0;w<512;w++)for(let lock of [0,1,12,256,511]){
     x=w;locked=lock;const v=analyze();
     if(!(v.C<=v.P&&v.P<=v.F&&v.P!==null))throw new Error('prices');
     if(v.M.some(t=>((x^t)&lock)||margins(t).some((a,i)=>a!=marg[i])))throw new Error('margins');
     if(v.delta&&(!v.M.includes(x^v.delta)||(lock===0&&count(v.delta)!=4)))throw new Error('witness');
     hits++
    }
    return hits
   })
  }
  await p.close()
 }
 }finally{await browser.close()}
 console.log(JSON.stringify(report,null,2));
 if(report.errors.length||report.external.length)process.exitCode=1
})().catch(e=>{console.error(e);process.exitCode=1})
