import assert from 'node:assert/strict';
import test from 'node:test';
import {JSDOM} from 'jsdom';
import {EditorView} from '@codemirror/view';
import {setupWholeEditor} from '../ui/whole-editor.js';

test('local whole editor preserves composition, runs editing commands, and locates real source ranges', async () => {
  const dom = new JSDOM('<main><textarea></textarea></main>', {pretendToBeVisual:true});
  const w = dom.window;
  for (const key of ['window','document','MutationObserver','HTMLElement','Node','Text','Window','navigator']) {
    Object.defineProperty(globalThis,key,{value:w[key],configurable:true});
  }
  w.Range.prototype.getClientRects = () => [];
  w.Range.prototype.getBoundingClientRect = () => ({top:0,bottom:0,left:0,right:0,width:0,height:0});
  const textarea = w.document.querySelector('textarea');
  const input = [], composition = [], positions = [];
  textarea.addEventListener('input',() => input.push(textarea.value));
  for (const event of ['compositionstart','compositionend']) textarea.addEventListener(event,() => composition.push(event));
  const editor = setupWholeEditor(textarea,{onCursor:point=>positions.push(point)});
  const emit = (node, name) => node.dispatchEvent(new w.Event(name,{bubbles:true}));
  const data = {levelId:'first',source:'intro h',level:{blocks:[],context:['h : P']}};
  try {
    textarea.value = data.source;
    textarea.focus();
    emit(textarea, 'compositionstart');
    editor.refresh(data);
    await new Promise(r=>setTimeout(r,30));
    assert.equal(textarea.hidden,false);
    emit(textarea,'compositionend');
    for (let tries=0; !textarea.hidden && tries < 100; tries++) await new Promise(r=>setTimeout(r,10));
    assert.equal(textarea.hidden,true);
    const content = w.document.querySelector('.cm-content');
    const view = EditorView.findFromDOM(content);
    assert.ok(view);
    assert.ok(w.document.querySelector('.cm-lineNumbers'));
    assert.ok(content.querySelector('.lean-syntax-tactic'));
    editor.refresh({...data,source:'interval_cases t'});
    assert.equal(content.querySelector('.lean-syntax-tactic').textContent,'interval_cases');
    const key = (name,code,mods={}) => content.dispatchEvent(new w.KeyboardEvent('keydown',{key:name,keyCode:code,bubbles:true,cancelable:true,...mods}));
    editor.refresh({...data,source:'have h : True := by'});
    editor.focusLine(1,40);
    key('Enter',13);
    assert.equal(textarea.value,'have h : True := by\n  ');
    assert.ok(input.length > 0);
    editor.refresh({...data,source:'\\forall'});
    editor.focusLine(1,30);
    key('Tab',9);
    assert.equal(textarea.value,'∀');
    editor.refresh({...data,source:'3 \\bullet'});
    editor.focusLine(1,30);
    key('Tab',9);
    assert.equal(textarea.value,'3 •');
    editor.refresh({...data,source:'\\<>'});
    editor.focusLine(1,30);
    key('Tab',9);
    assert.equal(textarea.value,'⟨⟩');
    assert.deepEqual(editor.cursor(),{line:1,column:2});
    assert.equal(textarea.selectionEnd,1);
    editor.refresh({...data,source:'/- outer /- nested -/ -/\nrfl'});
    assert.equal(content.querySelector('.lean-syntax-comment').textContent,'/- outer /- nested -/ -/');
    editor.refresh({...data,source:'',goalStates:[{context:['fromCursor : True']}]});
    editor.focusLine(1);
    key(' ',32,{ctrlKey:true});
    for (let tries=0; !w.document.querySelector('.cm-tooltip-autocomplete') && tries < 100; tries++) await new Promise(r=>setTimeout(r,10));
    assert.match(w.document.querySelector('.cm-tooltip-autocomplete')?.textContent || '',/fromCursor/);
    key('Escape',27);
    const source='intro p\nexact 𝕏';
    editor.refresh({...data,source,diagnostics:[{sourceLine:2,sourceColumn:7,sourceEndLine:2,sourceEndColumn:9,message:'Unknown identifier'}]});
    editor.focusLine(2,99);
    assert.deepEqual(editor.cursor(),{line:2,column:9});
    assert.deepEqual(positions.at(-1),editor.cursor());
    assert.equal(content.querySelector('.lean-error-range').textContent,'𝕏');
    assert.equal(content.querySelectorAll('.lean-line-error').length,1);
    emit(content,'compositionstart');
    emit(content,'compositionend');
    assert.deepEqual(composition.slice(-2),['compositionstart','compositionend']);
    editor.refresh({...data,levelId:'second',source:'rfl'});
    assert.equal(content.querySelector('.lean-line-error'),null);
    assert.equal(textarea.value,'rfl');
    assert.deepEqual(editor.cursor(),{line:1,column:1});
    key('z',90,{ctrlKey:true});
    assert.equal(textarea.value,'rfl');
  } finally { editor.destroy(); dom.window.close(); }
  assert.equal(textarea.hidden,false);
});

test('line editor expands the scalar product abbreviation without replacing the rest of the line',async()=>{
  const {setupLineEditor}=await import('../ui/line-editor.js');
  const dom=new JSDOM('<main></main>');
  const {window}=dom;
  try {
    const host=window.document.querySelector('main');
    let value;
    const editor=setupLineEditor(host,{onEdit:source=>{value=source;}});
    for(const shortcut of ['\\bullet','\\smul']){
      const left='3 '+shortcut;
      editor.refresh({source:left+' x'});
      editor.focusLine(1,left.length);
      const input=host.querySelector('input');
      const tab=()=>input.dispatchEvent(new window.KeyboardEvent('keydown',{key:'Tab',bubbles:true,cancelable:true}));
      assert.equal(tab(),false);
      assert.equal(value,'3 • x');
      assert.equal(input.selectionStart,3);
      assert.equal(tab(),true);
    }
  } finally {dom.window.close();}
});

test('a fact can be wrapped by application and composed with another multi-argument term',async()=>{
  const {createHaveEditor}=await import('../ui/have-editor.js');
  const {productLesson}=await import('../course/ring/product.js');
  const block=productLesson.blocks.find(b=>b.argumentKind==='have');
  const dom=new JSDOM('<main></main>');
  const doc=dom.window.document;
  let preview;
  const editor=createHaveEditor(doc,{block,onPreview:step=>{preview=step;}});
  doc.querySelector('main').append(editor.node);
  editor.update(['f : Nat → Nat → Nat','g : Nat → Nat','a : Nat','b : Nat']);
  const find=selector=>editor.node.querySelector(selector);
  const emit=(node,kind,props={})=>node.dispatchEvent(Object.assign(new dom.window.Event(kind,{bubbles:true,cancelable:true}),props));
  const input=(selector,val)=>{
    const control=find(selector);
    control.value=val;
    emit(control,control.tagName==='SELECT'?'change':'input');
  };
  const add=kind=>emit(find('.term-tray .term-'+kind),'click');
  const drag=(from,to)=>{
    const source=find(from), destination=find(to);
    const dataTransfer={types:[],setData(type){this.types.push(type);}};
    emit(source,'dragstart',{dataTransfer});
    emit(destination,'dragover',{dataTransfer});
    emit(destination,'drop',{dataTransfer});
    emit(source,'dragend',{dataTransfer});
  };
  try {
    input('.have-name','result');
    emit(find('.term-switch'),'click');
    add('ref');
    input('.term-surface .have-source','f');
    assert.equal(preview,null);
    assert.equal(editor.node.querySelectorAll('.term-parameter').length,2);
    assert.deepEqual([...editor.node.querySelectorAll('.term-expected')].map(n=>n.textContent),['Nat','Nat']);
    add('value');
    input('.have-argument','a');
    assert.equal(preview,null);
    drag('.term-tray .term-app','.term-parameter:last-child > .term-slot');
    add('ref');
    input('.term-parameter .have-source','g');
    add('value');
    input('.term-parameter .term-parameter .have-argument','b');
    assert.equal(preview.text,'have result := f a (g b)');
    const row=createHaveEditor(doc,{block,initial:preview});
    row.update(['f : Nat → Nat → Nat','g : Nat → Nat','a : Nat','b : Nat']);
    assert.equal(row.node.querySelectorAll('.term-card.term-app').length,2);
    assert.equal(row.node.querySelectorAll('.term-parameter').length,3);
    emit(find('.term-add'),'click');
    assert.equal(preview,null);
    emit([...editor.node.querySelectorAll('.term-minus')].at(-1),'click');
    assert.equal(preview.text,'have result := f a (g b)');
  } finally { dom.window.close(); }
});

test('product quick mode generates a single pair field and preserves it across the mode switch',async()=>{
  const {createHaveEditor}=await import('../ui/have-editor.js');
  const {productLesson}=await import('../course/ring/product.js');
  const block=productLesson.blocks.find(b=>b.argumentKind==='have');
  const dom=new JSDOM('<main></main>');
  try {
    const ctx=['n : Nat','pos : 0 < n','hall : ∀ (x : R), n • x = (0,0)'];
    let step;
    const editor=createHaveEditor(dom.window.document,{block,level:productLesson,onPreview:s=>{step=s;}});
    const get=q=>editor.node.querySelector(q);
    const fill=(q,value)=>{
      const n=get(q);n.value=value;
      n.dispatchEvent(new dom.window.Event(n.tagName==='SELECT'?'change':'input'));
    };
    editor.update(ctx,{simple:true});
    assert.equal(get('.term-composer').hidden,true);
    fill('.have-name','special');
    fill('.have-quick select','pos');
    assert.equal(editor.node.querySelectorAll('.quick-args input').length,0);
    fill('.have-quick select','hall');
    assert.equal(editor.node.querySelectorAll('.quick-args input').length,1);
    assert.equal(step,null);
    fill('.quick-args input','7，5');
    assert.equal(step.text,'have special := hall (7,5)');
    editor.update(ctx,{simple:false});
    assert.equal(get('.term-composer').hidden,false);
    assert.equal(get('.term-surface select').value,'hall');
    assert.equal(step.text,'have special := hall (7,5)');
    editor.update(ctx,{simple:true});
    assert.equal(get('.quick-args input').value,'(7,5)');
    editor.destroy();
  } finally {dom.window.close();}
});

test('term drawers commit exact, partial apply, scoped rewrites and blank existential witnesses',async()=>{
  const {createComposedStep}=await import('../ui/composed-step.js');
  const {allRingLevels:ringLevels}=await import('../course/ring/index.js');
  const {addMemFixture}=await import('../test/add-mem-fixture.mjs');
  const dom=new JSDOM('<main></main>');
  const doc=dom.window.document;
  const fire=(el,type)=>el.dispatchEvent(new dom.window.Event(type,{bubbles:true,cancelable:true}));
  try {
    for(const [levelId,code,expected] of [
      ['fixture','exact {arg}','exact addMem hs ht'],
      ['fixture','apply {arg}','apply addMem'],
      ['1-3','apply {arg}','apply primeFactors at hp'],
      ['1-1','rw {arg}','rw [← eq] at hp'],
      ['1-1','use {arg}','use (8,5)'],
    ]) {
      const level=levelId==='fixture'?addMemFixture:ringLevels.find(l=>l.id==='ring-'+levelId);
      const block=level.blocks.find(b=>b.code===code);
      let result;
      const editor=createComposedStep(doc,{level,block,onCommit:s=>{result=s;}});
      doc.querySelector('main').append(editor.node);
      const find=q=>editor.node.querySelector(q);
      const select=(q,item)=>{const field=find(q);field.value=item;fire(field,'change');};
      const add=token=>fire(find('.term-tray .term-'+token),'click');
      const fact=key=>{add('ref');select('.term-selected select',key);};
      editor.update({ready:true,prefix:'',target:'I (s + t)',context:[
        'addMem : ∀ {a b : R}, I a → I b → I (a + b)','hs : I s','ht : I t',
        'eq : n = 0',levelId==='1-3'?'hp : prime (N a * N b)':'hp : 0 < n',
      ]});
      editor.node.open=true;
      fire(editor.node,'toggle');
      assert.ok(find('.compose-step > button').disabled);
      if(code==='rw {arg}') {
        fact('eq');
        fire(find('.compose-rule .compose-actions button'),'click');
        select('.rewrite-location','hp');
      } else if(expected==='apply primeFactors at hp') {
        assert.ok(block.applyAt);
        fact('primeFactors');
        select('.compose-actions select.rewrite-location','hp');
      } else if(block.argumentKind==='witness') {
        add('value');
        const input=find('.have-argument');
        assert.equal(input.value,'');
        input.value='8,5';fire(input,'input');
      } else {
        fact('addMem');
        if(code.startsWith('apply')) assert.equal(find('.compose-actions select.rewrite-location').value,'⊢');
        assert.equal(editor.node.querySelectorAll('.term-parameter').length,2);
        if(code.startsWith('exact')) {
          assert.ok(find('.compose-step > button').disabled);
          fact('hs');fact('ht');
        }
      }
      assert.equal(find('.compose-preview').textContent,expected);
      fire(find('.compose-step > button'),'click');
      assert.equal(result.text,expected);
      editor.destroy();editor.node.remove();
    }
  } finally {dom.window.close();}
});
