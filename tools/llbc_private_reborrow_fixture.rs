// Closed flat-record fixture; no public App/reference or host capability ABI.
struct App { value: u32, begun: bool }
impl App {
    fn add(&mut self, delta:u32)->u32 {
        self.begun=true;
        self.value=self.value+delta;
        self.value
    }
}
fn forward(app:&mut App,delta:u32)->u32 { app.add(delta) }
pub fn run(value:u32,delta:u32)->u32 {
    let mut app=App{value,begun:false};
    forward(&mut app,delta)
}
