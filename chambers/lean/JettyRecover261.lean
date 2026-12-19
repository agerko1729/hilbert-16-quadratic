import JettyRead261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles Saddle Restoration Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
variable {p:Params} {m:Plane} {x y L I J:ℝ}
open Sct.Jump (Site F decode)
open Sct.Jump.Fade (axis paint ink tower)
open ChamberWeakWall (Wall)
variable {v:Site} {z:Space}
namespace Dock
open Vale (Pin)
open Vale.Germ (tuned)
open Sct.Jump.Fade (cap canvas)
variable (h:Dock p) {a:Site→Plane} (ha:Pin p (Ascend.vertex p) a)
  {H:Signed (field (model p)) (Ascend.vertex p)}
open Sct.Jump.Fade.Patch (Key floor rod bias gain Quarter Border)
variable {f:Coeff}
namespace Solve
variable (s:Solve a H)
include h ha
theorem recover:∀ᶠ w in 𝓝 (initial p),Shoots w → s.map (read H a w)=w.2.1:=by
  let off (w:Observation):=w.2.1.2.2.1-p.e
  have hz:off (initial p)=0:=sub_self _
  have hv:Continuous off:=by unfold off;fun_prop
  have ho:Tendsto (fun w=>(read H a w,off w)) (𝓝 (initial p)) (𝓝 (home p)):=by
    unfold home;rw [←hz];exact (h.tends_read ha H).prodMk_nhds (hv.tendsto _)
  filter_upwards [ho.eventually s.unique,h.accurate ha H] with w hs ht hw
  have he:lift p (read H a w,off w)=w.2.1:=by
    change paint (axis w.2.1) (p.e+(w.2.1.2.2.1-p.e)) (w.1^2*trim H a w)=w.2.1
    rw [(ht hw).1,ratio,mul_div_cancel₀ _ (pow_ne_zero _ hw.2.2.1.ne'),add_sub_cancel]
    exact back _
  have hh:problem a H (read H a w,off w)=0:=by
    unfold problem;rw [he];exact sub_self _
  have hg:s.e (read H a w)=off w:=hs hh
  rw [map,hg,he]
def Good (f:Coeff) (w:Key):=w∈Quarter ∧ JoinedIn U f (F (s.map w))
theorem frequent (hf:Label f p):∃ᶠ w in 𝓝 (point p),s.Good f w:=by
  apply (h.tends_read ha H).frequently
  apply ((mem_closure_iff_frequently.mp hf.2).and_eventually ((h.accurate ha H).and (s.recover h ha))).mono
  rintro w ⟨⟨hw,hf⟩,hh,hv⟩
  exact ⟨(hh hw).2,by rw [hv hw];exact hf⟩
end Solve
end Dock
end Chambers.Jetty