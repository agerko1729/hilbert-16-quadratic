import HingeOreTravel261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {d t s k l h:ℝ}
variable {R ε:ℝ} {P:ℝ→Coeff} {a b:Coeff}
open Skies.Median.Haven (Bare)
namespace Ore
variable {A B D W N:ℝ}

open FourCycles.Focus.General (mode D4 F4 order)
open FourCycles.Confinement (freq HasRay LyapOrder prod_radius)
theorem model (A B D W:ℝ):mode (field (F A B D W)) 0=⟨0,A,-B,1,-D,W-1⟩:=by
  let G := field (F A B D W)
  have h : freq G 0 = 1 := by simp [freq,G,field_det,positive]
  have hr : FourCycles.Focus.General.R G 0 = 0 := by
    simp [FourCycles.Focus.General.R,G,field,F,FourCycles.Poly.dx]
  have hk : FourCycles.Focus.General.K G 0 = 1 := by
    rw [FourCycles.Focus.General.K,h]
    simp [G,field,F,FourCycles.Poly.dx]
  change mode G 0 = _
  unfold mode
  simp only [FourCycles.Focus.General.poly,FourCycles.Focus.General.wave,FourCycles.Focus.General.back,
    FourCycles.Focus.General.frame,hr,hk]
  simp [FourCycles.Focus.General.original,G,field,F]
  try ring

theorem focal (A B D W:ℝ):Hopf.first (F A B D W) 0=first A B D W:=by
  rw [Hopf.first,model,FourCycles.Focus.General.D4_formula]
  dsimp [first,T]
  ring
theorem short (hz:vel f m=0) (ht:tr f m=0) (hd:0<det f m):
    ∃R>0,∀ᶠw in 𝓝 (f,m),vel w.1 w.2=0→∀y∈Ioo 0 R,HasRay (field w.1) w.2 y:=by
  have h:=Hopf.zeroTrace ht hd
  obtain ⟨H⟩:=h.sectionFlow
  obtain ⟨ε,hε,hh⟩:=prod_radius (FourCycles.Confinement.Hopf.hasRay H h)
  refine ⟨ε,hε,?_⟩
  filter_upwards [(Hopf.params.tendsto (f,m)).eventually hh] with w hh he y hy
  exact hh y (by rw [abs_of_pos hy.1];exact hy.2) ((field_eval ..).trans he) hy.1
theorem minus (ht:tr f 0=0) (ha:Land f) (hf:Hopf.first f 0<0):Inlet f:=by
  have hn:D4 (mode (field f) 0)<0:=neg_of_mul_neg_right hf (by norm_num)
  have hr:=Hopf.zeroTrace ht ha.room.det
  let P:=order hr (F4 _) hn.ne
  have hv:P.c<0:=mul_neg_of_pos_of_neg (div_pos hr.wpos (pow_pos hr.wpos _)) hn
  obtain ⟨R,hR,hu⟩:=short ha.axis.zero ht ha.room.det
  obtain ⟨r,hh,hs⟩:=Hopf.stable_test P hr (mul_pos_of_neg_of_neg hv neg_one_lt_zero) hR
  refine ⟨r,hh.1,fun _ hx=>hu.self_of_nhds ha.axis.zero _ ⟨hx.1,hx.2.trans_lt hh.2⟩,?_⟩
  have hi:=hs.self_of_nhds ha.axis.zero
  rw [mul_neg_one,neg_pos] at hi
  exact hi
theorem Open.dark (h:Open A B D W) (ht:first A B D W<0):Weak (F A B D W):=
  ⟨land.mpr h,flat ..,minus (flat ..) (land.mpr h) ((focal ..).trans_lt ht)⟩

end Ore

end Chambers.Hinge
