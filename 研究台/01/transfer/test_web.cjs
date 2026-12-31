'use strict';
const {chromium}=require('playwright');
const path=require('node:path'),{pathToFileURL}=require('node:url'),assert=require('node:assert/strict');
(async()=>{
 const browser=await chromium.launch({executablePath:process.env.CHROME_PATH||'C:\\Program Files\\Google\\Chrome\\Application\\chrome.exe',headless:true,args:['--disable-background-networking']});
 const widths=[1366,375,320],issues=[],requests=[];let tested=0;
 try{
  const tab=await browser.newPage();
  tab.on('pageerror',e=>issues.push(String(e)));
  tab.on('request',r=>{if(!r.url().startsWith('file:'))requests.push(r.url())});
  await tab.route(/^https?:\/\//,r=>r.abort());
  await tab.goto(pathToFileURL(path.join(__dirname,'scores.html')).href);
  for(const width of widths){
    await tab.setViewportSize({width,height:800});
    for(let i=0;i<4;i++){
      await tab.locator('[data-example="'+i+'"]').click();
      assert.equal(await tab.locator('#grid .chosen').count(),[5,6,3,6][i]);
      assert.equal(await tab.locator('#summary b').nth(2).innerText(),String([5,6,3,6][i]));
      assert(await tab.evaluate(()=>document.body.scrollWidth<=innerWidth));
      await tab.locator('#grid button').first().click();
      assert.equal(await tab.locator('#grid .focus').count(),1);
      await tab.locator('#grid button').first().click();
      assert.equal(await tab.locator('#grid .focus').count(),0);
      tested++;
    }
    await tab.locator('#x').fill('5 2 -3');
    await tab.locator('#u').fill('1,1');await tab.locator('#v').fill('1,1');
    await tab.locator('.go').click();
    assert.equal(await tab.locator('#grid .chosen').count(),10+1);
    await tab.locator('#y').fill('bad');
    await tab.locator('.go').click();assert(await tab.locator('#output').isHidden());
    assert((await tab.locator('#err').innerText()).includes('请检查'));
  }
  const browserChecks=await tab.evaluate(()=>{
    let total=0;
    for(let mask=0;mask<4096;mask++){
        const cells=Array.from({length:6},(_,i)=>[mask>>i&1,mask>>(i+6)&1]);
        const target=cells.some(([a,b])=>cells.some(([x,y])=>x!==a&&y!==b))?2:1;
        if(optimize(cells).pick.size!==target)throw Error('mismatch');
        total++;
    }
    return total;
  });
  assert.deepEqual(issues,[]);assert.deepEqual(requests,[]);
  console.log(JSON.stringify({widths,presets:tested,exhaustive:browserChecks,errors:issues,external_requests:requests},null,2));
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
