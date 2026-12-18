import SkiesCrop261

/-! Transverse and homogeneous velocities during the
secant step. -/
open Set Function
noncomputable section
namespace Chambers.Skies.Trim
open Chambers.Affine Wheel
open Trine (Data)
variable (r : Trim)
def fld (s : ℝ) := change r.M r.off (r.w.shade s).f
def low (p : Plane) (s : ℝ) := (r.w.k*r.w.bridgeLine p*r.w.splitLine p+s*r.Q p,r.Q p)
def highQ (p : Plane) := p.1*p.2-r.u*p.2*(p.1+r.w.A*r.w.v*p.2)
def highV (p : Plane) (s : ℝ) := (r.w.k*r.w.arcBridge (p,0)*r.w.arcSplit (p,0)+s*r.highQ p,r.highQ p)
structure Full : Prop extends r.Ok where
  hc : 0<r.c
  hb : r.c<r.b

namespace Full
variable {r} (h : r.Full) (s : ℝ)
include h

theorem roots : (r.crop s).Roots := h.toOk.root' h.hc h.hb s
theorem push : Pushes r.M r.off (r.w.shade s).f (r.fld s) := change_spec _ _ _ h.toOk.direct.ne'
theorem back_low (p : Plane) : vel (r.crop s).f (r.map p)=act r.M (r.low p s) := by
  rw [(h.roots s).move,h.toOk.split,h.toOk.bridge,excess]
  have hh := h.toOk.transverse p
  rw [show Data.driftQ (r.map p)=r.Q p/r.a by apply (eq_div_iff h.toOk.ap.ne').mpr;rw [mul_comm,hh]]
  have he : (r.crop s).k=r.w.k/r.d := rfl
  ext <;> simp [he,M,act,low,X] <;> field_simp [h.toOk.ap.ne',h.toOk.dp.ne']
  ring

theorem high_split (p : Plane) : (r.crop s).arcSplit (act r.M p,0)=r.d*r.w.arcSplit (p,0) := by
  unfold Data.arcSplit
  rw [show (r.crop s).B*(r.crop s).C=r.a*(r.w.B*r.w.C-r.u*r.j) from h.toOk.prod]
  simp [act,M];field_simp [h.toOk.ap.ne'];unfold d j;ring
theorem high_bridge (p : Plane) : (r.crop s).arcBridge (act r.M p,0)=r.d*r.w.arcBridge (p,0) := by
  unfold Data.arcBridge
  rw [show (r.crop s).A*(r.crop s).v=r.w.A*r.w.v*r.a from r.ext_prod]
  simp [act,M];field_simp [h.toOk.ap.ne'];unfold d;ring
theorem high_Q (p : Plane) : Data.arcQ (act r.M p,0)=r.highQ p/r.a := by
  simp [Data.arcQ,act,M,highQ,d];ring
theorem back_high (p : Plane) : hom (r.crop s).f (act r.M p) 0=act r.M (r.highV p s) := by
  have hh := (h.roots s).high_move (act r.M p,0)
  rw [h.high_split s,h.high_bridge s,h.high_Q,excess] at hh
  have he : (r.crop s).k=r.w.k/r.d := rfl
  refine hh.trans ?_
  ext <;> simp [he,M,act,highV,X] <;> field_simp [h.toOk.ap.ne',h.toOk.dp.ne']
  ring
theorem old_high (p : Plane) :
    hom (r.w.shade s).f p 0=(r.w.k*r.w.arcBridge (p,0)*r.w.arcSplit (p,0)+s*(p.1*p.2),p.1*p.2) := by
  have hh := (h.root.shade_good s).high_move (p,0)
  rw [Data.shade_val,show Data.arcQ (p,0)=p.1*p.2 by simp [Data.arcQ]] at hh
  exact hh
theorem low_turn (p : Plane) :
    wedge (vel (r.w.shade s).f p) (r.low p s) =
      r.w.k*(r.w.bridgeLine p)^2*r.w.splitLine p*(r.t-r.u*p.2) := by
  rw [h.root.shadow_move];unfold wedge low Q;ring
theorem high_turn (p : Plane) :
    wedge (hom (r.w.shade s).f p 0) (r.highV p s) =
      r.w.k*(r.w.arcBridge (p,0))^2*r.w.arcSplit (p,0)*(-r.u*p.2) := by
  rw [h.old_high];unfold wedge highV highQ Data.arcBridge;dsimp;ring
theorem end_ne (hs : 0<s) (p : Plane) (hy : p.2<0) (ha : ang (r.w.shade s).f p=0) :
    r.w.arcBridge (p,0)≠0 := by
  intro he
  change wedge p (hom (r.w.shade s).f p 0)=0 at ha
  rw [h.old_high s p,he] at ha
  have hp : 0<p.1 := by
    simp [Data.arcBridge] at he
    linarith only [he,mul_neg_of_pos_of_neg (mul_pos h.root.posA h.root.v) hy]
  simp [wedge] at ha
  linarith only [ha,mul_neg_of_pos_of_neg (sq_pos_of_pos hp) hy,mul_pos (mul_pos hs hp) (sq_pos_of_neg hy)]

end Full
end Chambers.Skies.Trim