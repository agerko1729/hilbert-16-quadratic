import RimMatched261
import RimMissing261
import BautinOrbit261

/-! Exclusion of bounded carriers at a third-order mark. -/
open Set
noncomputable section
namespace Chambers.Bautin.Comparison
open FourCycles FourCycles.Saddle
theorem mismatch (p : Params) (hp : p.saddleRange) (hk : 0<p.k) (ht : p.k≠2/3)
    (hm : p.p=p.pStar) (ha : p.α=0) (hb : p.β≠0) (hw : p.θ=p.β*p.f p.p)
    {x y : ℝ} (hx : 0<x) (hxA : x<p.A) (hAy : p.A<y)
    (he : height p x=height p y) (hW : W p x=W p y) : False := by
  have hq : p.q ≠ -1 := by
    have hi : p.p < 1 := (div_lt_one (by linarith [hp.1])).mpr (by linarith)
    rw [hm,Params.pStar,Params.k] at hi
    linarith
  have hS : S p x < S p y := Real.rpow_lt_rpow hx.le (hxA.trans hAy) hk
  have hv := force_difference p hp hq hk hx hxA hAy he
  rw [hW,sub_self,ha,zero_mul,add_zero,hw] at hv
  have hh := (mul_eq_zero.mp hv.symm).resolve_left (sub_pos.mpr hS).ne'
  have hi : FourCycles.Saddle.D p x y = p.f p.p := by
    apply mul_left_cancel₀ hb
    linarith only [hh]
  have hd := (div_eq_iff (sub_pos.mpr hS).ne').mp hi
  apply height_distinct p hp hm ht hx (hxA.trans hAy) he
  unfold unitPart
  linarith only [hd]
end Chambers.Bautin.Comparison

namespace Chambers.Bautin
open Chambers.Wheel (Missing missing_push missing_scale weak_rotor)
open Chambers.Wheel.Hyperbola (Shifted)
open Chambers.Affine
variable {f : Coeff} {a : Plane}

theorem Range.missing {q c : ℝ} (h : Range q c) (hf : good (model (opposite q c)))
    (hb : vel (model (opposite q c)) (shift q c)=0)
    (ht : tr (model (opposite q c)) (shift q c)=0)
    (hd : 0<det (model (opposite q c)) (shift q c)) :
    Missing (model (opposite q c)) (shift q c) := by
  let p := opposite q c
  let v := shift q c
  let g := change Id2 (-v) (model p)
  have hm : Pushes Id2 (-v) (model p) g := change_spec _ _ _ id_pos.ne'
  have he : Wheel.Hyperbola.center p=v := by
    have hc := h.damping
    have hq := h.lower
    ext <;> simp [Wheel.Hyperbola.center,v,shift,p,opposite,A,scale]
    field_simp
  have hsp (x : Plane) : vel g x=vel (model p) (x+v) := by
    simpa only [act_id,add_neg_cancel_right] using hm.forward (x+v)
  have hv : Shifted g p := by
    refine ⟨h.hp,h.lower,fun x => ?_⟩
    rw [hsp,he,←field_eval]
    rfl
  have hz : vel g 0=0 := by rw [hsp,zero_add];exact hb
  have h₁ := hm.eigenvalues v
  rw [act_id,add_neg_cancel] at h₁
  have hdet : 0<det g 0 := h₁.2.symm ▸ hd
  have ha : 0<g 7 := by
    have hk := hv.y (1,0)
    have hl := hv.y (-1,0)
    simp [vel,hom] at hk hl
    linarith [hv.range.1]
  have hg := push_good hm hf
  apply Missing.pull hm
  rw [Wheel.place,act_id,add_neg_cancel]
  intro K hK
  have hr := hK.guard (weak_rotor hz (h₁.1.trans ht) hdet ha) hdet
  obtain ⟨l,r,hl,hlA,hAr,he,hf⟩ := hv.matched hr (Zeros.finite (leading_of_good_infinity hg.1) hg.2)
  exact Comparison.mismatch p h.hp (sub_pos.mpr h.upper) (by
    change 1-q≠2/3
    intro he; exact h.third (by linarith)) h.star h.alpha h.beta h.both hl hlA hAr he hf

theorem canonical_missing (ha : a ∈ BautinBands.canonical) : Missing (F a) 0 := by
  obtain ⟨u,n,M,h,hM⟩ := choice ha
  let q := u/(1+u)
  let c := n/(1+u)
  let f := scale q c • horizontal u n
  let g := model (opposite q c)
  let v := shift q c
  have hm : Pushes (basis q c) v f g := h.push
  have hf : good f := smul_good h.opp.nz (push_good hM.inverse ((good_iff a ha.1).mpr ha))
  have hz : vel f 0=0 ∧ tr f 0=0 ∧ 0<det f 0 := by
    simp [f,vel,hom,horizontal,tr,det]
    exact h.opp.nz
  have hv := hm.eigenvalues 0
  have he := hm.forward 0
  rw [act_zero,zero_add] at hv he
  rw [hz.1,act_zero] at he
  have hg := h.opp.missing (push_good hm hf) he (hv.1.trans hz.2.1) (hv.2.symm ▸ hz.2.2)
  exact (missing_push hM).mp ((missing_scale h.opp.nz).mpr ((missing_push hm).mpr hg))

theorem missing {z : Mark} (hz : z ∈ Weak) : Missing z.1 z.2 := by
  obtain ⟨hd,he⟩ := data_chart hz
  rw [←he]
  generalize data z = y at hd ⊢
  rcases y with ⟨a,x,r,k,w,p⟩
  obtain ⟨ha,hx,_,hk,hw,_⟩ := hd
  change x ≠ 0 at hx
  change k < 0 at hk
  change 0 < w at hw
  exact (missing_push (build_spec hk.ne)).mp ((missing_push (normal_push a hx hw.ne')).mpr
    ((missing_scale hw.ne').mp (canonical_missing ha)))

end Chambers.Bautin
