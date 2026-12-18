import DuplexLift261
import FourCycles.RayVariation

/-! On the zero-trace sheet the second variation moment
drops out at a neutral external orbit. This ratio proof
uses the actual trajectory and calibrated physical columns. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Fence.Port.Ratio
open FourCycles Variation Restoration
open Ascend.Motion (col)
variable {p : Params} {x : ℝ} {m : Plane}

theorem columns {a b : ℝ} (v : Columns p a b) (ha : 0<p.A ∧ 0<p.q) (hr : p.R p.A=0)
    (hn : v.path.w v.path.T=1) : a=b₀ p*b := by
  have hk : κ p=0 := by simp [κ,hr]
  have hv : 0<v.normal := neg_pos.mpr v.orientation
  have he : v.normal*a=b₀ p*v.path.horizontal := by
    simpa only [Columns.normal,hn,hk,one_mul,add_zero,sub_self,zero_mul] using v.first.integrated_general ha
  have hf : v.normal*b=v.path.horizontal := by
    simpa only [Columns.normal,hn,one_mul,zero_add,zero_mul,add_zero,sub_self] using v.second.integrated_general ha
  apply mul_left_cancel₀ hv.ne'
  rw [he,←hf];ring

theorem germ {D : Family} (g : Variation.Germ p D x) (ha : 0<p.A ∧ 0<p.q)
    (hr : p.R p.A=0) (hd : deriv (slice D 0) x=0) : Da D x=b₀ p*Db D x := by
  obtain ⟨L,hT,he⟩ := g.loop
  obtain ⟨w⟩ := g.window hT he
  have h : Variation.Regular w.maps p D (x,0) := w.regular
  have hm := h.multiplier g.root
  rw [radial_eq (h.ddisp.differentiableAt (by norm_num)),hd,add_zero,mul_one] at hm
  have hh : Variation.Regular w.maps p D (point x 0) := h
  have hv := columns (hh.columns g.root) (by simpa using ha) (by simpa using hr) hm
  simpa only [point_zero,shift_zero,adjusted,Variation.offset,mul_zero,zero_div,zero_smul,sub_zero,Da,Db,change,drift] using hv

theorem affine (hr : p.R p.A=0) : ChamberSourceVariation.affine p=p.vary := by
  funext z
  simp [ChamberSourceVariation.affine,Params.vary,hr]

theorem effect {a : Ascend.Base → Plane} (hp : Two.Bay p) (hr : p.R p.A=0)
    (he : a (Ascend.base p)=m) (hs : AnalyticAt ℝ a (Ascend.base p)) (ht : Two.Touch p m x) :
    col (Ascend.gapD p a) (Ascend.Y p) (x,Ascend.base p)=
      b₀ p*col (Ascend.gapD p a) Ascend.bias (x,Ascend.base p) := by
  have hD : AnalyticAt ℝ (Ascend.gapD p a) (x,Ascend.base p) :=
    (Ascend.regular_ray (Ascend.fit_reg p).contDiffAt.analyticAt hs
      (by simpa [he] using ht.1.ray) (by simpa [he] using ht.1.zero)).1
  obtain ⟨h₁,h₂⟩ := Ascend.cols hD.differentiableAt
  rw [←h₁,←h₂,Ascend.view_eq]
  let b := a ∘ Ascend.lane p
  have hb : b 0=m := by simp [b,he]
  have hb' : AnalyticAt ℝ b 0 := by
    rw [←Ascend.lane_zero p] at hs
    exact hs.comp (Ascend.lane_reg p).contDiffAt.analyticAt
  have heq : ChamberSourceVariation.ray p b=Variation.ray p b := by
    funext z;rw [ChamberSourceVariation.ray,affine hr];rfl
  have hz : slice (Variation.ray p b) 0=Two.σ p m := by rw [←heq];exact Ascend.slice_eq hb
  change Da (ChamberSourceVariation.ray p b) x=b₀ p*Db (ChamberSourceVariation.ray p b) x
  rw [heq]
  obtain ⟨g,_⟩ := ray_germ_at hb' (by rw [hb];exact ht.1.pos) (by rw [hb];exact ht.1.zero)
    (by rw [hb];exact ht.1.ray) ((congrFun hz _).trans (sub_eq_zero.mpr ht.1.fix))
  exact germ g ⟨hp.A,hp.q⟩ hr (by rw [hz];exact ht.2)

theorem bias {a : Ascend.Base → Plane} (hp : Two.Bay p)
    (he : a (Ascend.base p)=m) (hs : AnalyticAt ℝ a (Ascend.base p)) (ht : Two.Touch p m x) :
    0<col (Ascend.gapD p a) Ascend.bias (x,Ascend.base p) := by
  open One.Stable in
  let g : Drive := ⟨0,0,1⟩
  let v (t : ℝ) : Ascend.Base := (p.A,p.e,p.j+t)
  have hv : v 0=Ascend.base p := by simp [v,Ascend.base]
  have heq (t : ℝ) : g.shift p t=Ascend.fit p (v t) := by simp [Drive.shift,g,v,Ascend.fit]
  let b := a ∘ v
  have hb : b 0=m := by simp [b,hv,he]
  have hb' : AnalyticAt ℝ b 0 := by
    rw [←hv] at hs
    exact hs.comp (by apply ContDiffAt.analyticAt;unfold v;fun_prop)
  have hG : Cross (g.shift p 0) (b 0) x := by simpa [hb] using ht.1
  have hR : deriv (rayReturn (g.shift p 0).field (b 0)) x=1 := by
    rw [Drive.zero,hb];exact sub_eq_zero.mp ((Confinement.delta_eq ht.1.ray ht.1.zero).symm.trans ht.2)
  have hu := g.increases hb' ⟨hp.A,hp.q⟩ (by simp [Drive.eval,g]) hG hR
  have hD : AnalyticAt ℝ (Ascend.gapD p a) (x,Ascend.base p) :=
    (Ascend.regular_ray (Ascend.fit_reg p).contDiffAt.analyticAt hs
      (by simpa [he] using ht.1.ray) (by simpa [he] using ht.1.zero)).1
  have hd : HasDerivAt (fun t => (x,v t)) Ascend.bias 0 := (hasDerivAt_const 0 x).prodMk
    ((hasDerivAt_const 0 p.A).prodMk ((hasDerivAt_const 0 p.e).prodMk ((hasDerivAt_id' 0).const_add p.j)))
  have h₁ := (hD.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by rw [hv])).deriv
  have h₂ : (fun t => g.gap p b (t,x))=Ascend.gapD p a ∘ (fun t => (x,v t)) := by
    funext t;rw [Drive.gap,heq];rfl
  rw [h₂,h₁] at hu;exact hu
end Chambers.Fence.Port.Ratio