import CoveTogether261
import CovePass261
import CoveRise261

/-! No homoclinic in the terminal strip of the
    entire simultaneous wall. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
variable {b:Plane} (c:Link b) (h:Chart b)
def clock (t:ℝ):=Real.log (pulse c t)
def grad (t:ℝ):= -pace c t*ChamberAffineAct.G b.1 (height c t)
def terminal:=Real.log (G b (top c))
include h
theorem steps (t:ℝ):Graph.step b.1 (K b) (clock c) (height c) t (grad c t):=by
  have hp:=positive_pulse c h t
  have hh:=rates c h t
  refine ⟨(hh.2.log hp.ne').congr_deriv ?_,
    ((ChamberAffineAct.dz_H h.1.1.1 (side c h t).1).comp _ hh.1).congr_deriv ?_⟩
  · unfold right ChamberAffineMotion.Y grad pace
    change _*(-ChamberAffineAct.G b.1 (height c t)*pulse c t)/pulse c t=_
    field_simp
  unfold left ChamberAffineMotion.X clock grad pace
  rw [Real.exp_log hp]
  unfold height pulse;dsimp only [comp_apply];ring
theorem rises (t:ℝ) (ht:height c t<0):0<grad c t:=by
  have hs:=side c h t
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (positive_scale c h t))
    (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht (sub_pos.mpr hs.2)) (by linarith only [hs.1]))
theorem falls (t:ℝ) (ht:0<height c t):grad c t<0:=by
  have hs:=side c h t
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (positive_scale c h t))
    (div_pos (mul_pos ht (sub_pos.mpr hs.2)) (by linarith only [hs.1]))
theorem ticks {l:Filter ℝ} (he:Tendsto c.z l (𝓝 (top c))):Tendsto (clock c) l (𝓝 (terminal c)):=by
  have hh:0<G b (top c):=div_pos h.kp (sub_pos.mpr (end_side c h).1)
  have ht:=(ends c h he).2
  rw [←(end_side c h).2.2] at ht
  exact (Real.continuousAt_log hh.ne').tendsto.comp ht
theorem graphs {s t:ℝ} (u:Turns c s t):clock c s<clock c t ∧
    Graph.graph b.1 (K b) (clock c s) (clock c t) (Ioo (-b.1) 0) ∧
    Graph.graph b.1 (K b) (clock c s) (clock c t) (Ioc 0 1):=by
  have hx:Continuous (clock c):=continuous_iff_continuousAt.mpr fun t=>(steps c h t).1.continuousAt
  have hy:Continuous (height c):=continuous_iff_continuousAt.mpr fun t=>(rates c h t).1.continuousAt
  have hb:0∈Ioo s t:=⟨u.start,u.stop⟩
  have h₁:=Graph.draw (S:=Ioo (-b.1) 0) h.1.1.1 hb hx.continuousOn hy.continuousOn
    u.first u.last (side c h 0).1 (fun a ha=>⟨(side c h _).1,u.inside a ha⟩)
    (fun a ha _=>⟨_,rises c h a (u.inside a ha),steps c h a⟩)
  refine ⟨h₁.1,h₁.2,?_⟩
  let X:=Graph.jump s t (clock c) (terminal c)
  let Y:=Graph.jump s t (height c) 1
  have hi:Continuous X:=Graph.continuous_jump hx (ticks c h (earlier c)) (ticks c h (later c))
  have hj:Continuous Y:=Graph.continuous_jump hy (ends c h (earlier c)).1 (ends c h (later c)).1
  have hp {a:ℝ} (ha:a∈Ioo (-1) 1) (hn:a≠0):0<height c (Graph.whereAt s t a):=
    (Graph.location ha hn).elim (u.ahead _) (u.after _)
  have he:MapsTo Y (Ioo (-1) 1) (Ioc 0 1):=by
    intro a ha
    rcases eq_or_ne a 0 with rfl|hn
    · simp [Y]
    simp only [Y,Graph.jump,ite_eq_right hn]
    exact ⟨hp ha hn,(side c h _).2.le⟩
  have hb':(0:ℝ)∈Ioo (-1) 1:=by norm_num
  have h₂:=Graph.draw h.1.1.1 hb' hi.continuousOn hj.continuousOn (by simp [Y,u.first]) (by simp [Y,u.last])
    ((neg_neg_of_pos h.1.1.1).trans (he hb').1) he (fun a ha hn=>⟨_,mul_pos_of_neg_of_neg (falls c h _ (hp ha hn))
      (neg_neg_of_pos (inv_pos.mpr (sq_pos_of_ne_zero hn))),Graph.carry hn (steps c h _)⟩)
  simpa only [X,Graph.start,Graph.finish] using h₂.2
include c in
theorem no_link (hr:b.1≤1/100):False:=by
  obtain ⟨s,t,hx⟩:=two c h
  obtain ⟨he,⟨y,hy,hy'⟩,⟨z,hz,hz'⟩⟩:=graphs c h hx
  exact ChamberAffineNoLoop.no_match h.1.1.1 hr he hz hy hz' hy'
theorem small (hr:b.1≤1/100):¬circuit (F (map b)):=by
  intro he
  have hw:High (decode (map b)):=high h.wall h.1.qp
  obtain ⟨m,hk,hh⟩:=hw.curl he
  obtain ⟨z⟩:=hk.curve hw hh
  have hp:ChamberSingleLoop.Profile (decode (map b)):=⟨hw.mode.2.2.1,hw.bound.1.2.1,hw.bound.2.1,hw.mode.2.1,hw.bound.2.2.1⟩
  obtain ⟨c,_,_,_⟩:=z.retime (ChamberSingleLoop.region hp z)
  exact no_link c h hr
end Chambers.Sct.Jump.Shoal.Cove
