// Browser host glue: consume audio in an analyser only, never a recorder or track.
export function createTabAudio({mediaDevices, createContext, onState}) {
 let generation=0, active=null, pending=false;
 const supported=typeof mediaDevices?.getDisplayMedia==='function' && typeof createContext==='function';
 const close=({stream,context,source,analyser}={})=>{
  stream?.getTracks().forEach(track=>track.stop());
  source?.disconnect();
  analyser?.disconnect();
  if(context && context.state!=='closed')void context.close().catch(()=>{});
 };
 function stop(message='Tab sharing stopped.') {
  generation++;
  pending=false;
  if(active)close(active);
  active=null;
  onState({supported,pending,sharing:false,analyser:null,message});
 }
 async function start() {
  if(!supported || pending || active)return;
  const token=++generation, session={};
  pending=true;
  onState({supported,pending,sharing:false,analyser:null,message:'Choose a browser tab and turn on tab audio.'});
  try {
   session.stream=await mediaDevices.getDisplayMedia({
    video:{displaySurface:'browser'},audio:{suppressLocalAudioPlayback:false},
    selfBrowserSurface:'exclude',systemAudio:'exclude',windowAudio:'exclude',monitorTypeSurfaces:'exclude',
   });
   if(token!==generation){close(session);return;}
   const [video]=session.stream.getVideoTracks(), audioTracks=session.stream.getAudioTracks();
   if(video?.getSettings().displaySurface!=='browser') {
    close(session);stop('Choose a browser tab, not a window or screen.');return;
   }
   if(audioTracks.length!==1 || audioTracks[0].readyState!=='live') {
    close(session);stop('No tab audio was shared. Use a browser that supports tab audio and turn it on in the sharing picker.');return;
   }
   // The picker requires a video track. Discard it and never read any frames.
   session.stream.getVideoTracks().forEach(track=>track.stop());
   const track=audioTracks[0];
   track.addEventListener('ended',()=>{if(token===generation)stop();},{once:true});
   active=session;
   session.context=createContext();
   session.source=session.context.createMediaStreamSource(session.stream);
   session.analyser=session.context.createAnalyser();
   session.analyser.fftSize=1024;
   session.analyser.smoothingTimeConstant=.62;
   session.source.connect(session.analyser); // No connection to audio output.
   pending=false;
   onState({supported,pending,sharing:true,analyser:null,message:'Starting tab audio…'});
   await session.context.resume();
   if(token!==generation)return;
   if(track.readyState!=='live'){stop();return;}
   onState({supported,pending,sharing:true,analyser:session.analyser,message:'Live tab audio. Nothing is recorded or added to the mix.'});
  } catch(error) {
   if(token!==generation)return;
   if(active!==session)close(session);
   stop(error?.name==='NotAllowedError'||error?.name==='AbortError'
    ? 'No tab shared.' : 'Could not start tab audio. Try sharing a tab with audio.');
  }
 }
 return {supported,start,stop};
}
