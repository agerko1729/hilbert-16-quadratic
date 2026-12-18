import SkiesOcclude261

/-! Inward comparison from a mixed circuit. The open
secant half-planes delimit the affine and infinite parts
of the region accessible from the pivot. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Wheel Skies Chart
variable (w : Data)
def centerR (g : Coeff) := change posFlip w.eastBase g
theorem flip_id (x : Plane) : act posFlip (act posFlip x)=x := by ext <;> simp [act,posFlip]
theorem flip_det : determinant posFlip= -1 := by norm_num [determinant,posFlip,wedge]
theorem center_push (g : Coeff) : Pushes posFlip w.eastBase g (w.centerR g) := by
  apply change_spec;rw [flip_det];norm_num

namespace Roots
variable {w} (h : w.Roots) {N : Network w.f} {g : Coeff} {K : Set Plane}
include h

theorem scopeR (hN : N.Pivot w.r) (H : Framed (w.centerR w.f) K (extFrame posFlip w.eastBase '' N.support)) :
    (∀x,act posFlip x+w.eastBase∈K ∪ Wheel.inner K → x.2<0 ∧ 0<w.splitLine x) ∧
    (∀x≠0,¬reaches K (act posFlip x) → x.2<0 ∧ 0<w.arcSplit (x,0)) := by
  obtain ⟨hy,_⟩ := H.line (a:=0) (b:=1) (one_div_pos.mpr h.v) (by
    rintro _ ⟨q,hq,rfl⟩
    simp [ext_apply,posFlip,act,eastBase,neg_div]
    linarith only [(h.east_net hN hq).1])
  obtain ⟨hL,_⟩ := H.line (a:=1) (b:=w.B*w.C) h.splitR (by
    rintro _ ⟨q,hq,rfl⟩
    have hh := (h.east_net hN hq).2
    unfold arcSplit at hh
    rw [w.mark]
    simp [ext_apply,posFlip,act,eastBase,splitLine,neg_div]
    linarith only [hh])
  constructor
  · intro x hx
    have h₁ := hy _ hx
    have h₂ := hL _ hx
    rw [w.mark] at h₂
    simp [act,posFlip,eastBase,neg_div,splitLine] at h₁ h₂
    exact ⟨by linarith only [h₁],by unfold splitLine;linarith only [h₂]⟩
  intro x hx hn
  have hu : act posFlip x≠0 := by intro he;rw [←flip_id x,he,act_zero] at hx;exact hx rfl
  obtain ⟨a,ha,q,hq,he⟩ := H.escape _ hu hn
  have hw : q.2=0 := congrArg Prod.snd he
  have he' : q.1=a • x := by
    have hh := congrArg (fun p : Space=>act posFlip p.1) he
    simpa only [ext_apply,hw,zero_smul,add_zero,act_scale,flip_id] using hh
  obtain ⟨h₁,h₂⟩ := h.east_net hN hq
  rw [he'] at h₁
  have hs : w.arcSplit q=a*w.arcSplit (x,0) := by unfold arcSplit;rw [hw,he'];simp;ring
  rw [hs] at h₂
  exact ⟨neg_of_mul_neg_right h₁ ha.le,pos_of_mul_pos_right h₂ ha.le⟩

theorem blockR (hN : N.Pivot w.r) (hz : vel g w.r=0) (hd : 0<det g w.r) (ht : 0<tr g w.r)
    (hs : SimpleZeros g) (hi : ¬badInfinity g)
    (he : ∀x,x.2<0 → 0<w.splitLine x → (vel g x=0 → x=w.r) ∧ wedge (vel w.f x) (vel g x)≤0)
    (hu : ∀x,x.2<0 → 0<w.arcSplit (x,0) → ang g x=0 → wedge (hom w.f x 0) (hom g x 0)<0) :
    Tests.Present (field g) w.r := by
  let f := w.centerR w.f
  let a := w.centerR g
  have hf := w.center_push w.f
  have hg := w.center_push g
  have hS : Ribbon w.f w.r N.support := .inr ⟨_,hN,rfl⟩
  have hp : 0<determinant posFlip*Network.sense w.f w.r := by
    rw [flip_det,h.sense,w.mark,neg_one_mul]
    exact neg_pos.mpr (div_neg_of_neg_of_pos (by norm_num) h.v)
  obtain ⟨K,H⟩ := framed hN hf w.eat hp
  obtain ⟨hA,hB⟩ := h.scopeR hN H
  have hsole (p : Plane) (hx : p∈closure (Wheel.inner K)) (hz : vel a p=0) : p=0 := by
    obtain ⟨q,rfl⟩ := surj_frame hg p
    obtain ⟨hy,hl⟩ := hA q ((H.toSweep.closure_cases hx).elim Or.inr (fun he=>Or.inl he.1))
    rw [(he _ hy hl).1 ((frame_zeros hg _).mp hz),w.eat]
  have hh : Within a f K := by
    intro x hx
    obtain ⟨q,rfl⟩ := surj_frame hg x
    obtain ⟨hy,hl⟩ := hA q hx
    rw [hf.forward,hg.forward,act_wedge,flip_det,neg_one_mul]
    exact neg_nonneg.mpr (he _ hy hl).2
  have hb : StrictEnd a f K := by
    intro x hx hn hz
    let y := act posFlip x
    have hv : x=act posFlip y := (flip_id _).symm
    have hq : y≠0 := by intro he;rw [hv,he,act_zero] at hx;exact hx rfl
    rw [hv] at hn hz ⊢
    obtain ⟨hy,hl⟩ := hB _ hq hn
    have ha : ang g y=0 := by
      change wedge (act posFlip y) (hom a (act posFlip y) 0)=0 at hz
      rw [hg.boundary,act_wedge,flip_det,neg_one_mul,neg_eq_zero] at hz;exact hz
    rw [hf.boundary,hg.boundary,act_wedge,flip_det,neg_one_mul]
    exact neg_pos.mpr (hu _ hy hl ha)
  have hp' := (hf.eigenvalues w.r).1
  rw [w.eat,h.east_sign] at hp'
  have ht' : 0<tr f 0 := hp'.symm ▸ div_pos (h.low hS) h.v
  have hd' := hg.eigenvalues w.r
  have hz' := (frame_zeros hg _).mpr hz
  rw [w.eat] at hd' hz'
  have hrot := inward_rotor H.toRotor ht' hz' (hd'.2.symm ▸ hd) (hd'.1.symm ▸ ht) (by
    filter_upwards [(inner_open H.closed).mem_nhds H.toSweep.origin] with q hq
    exact hh q (.inr hq))
  have hNf := Zeros.finite (leading_of_good_infinity (mt hf.inverse.infinity h.chart.infty.1)) (simple_push hf h.regular_roots)
  have hNg := Zeros.finite (leading_of_good_infinity (mt hg.inverse.infinity hi)) (simple_push hg hs)
  obtain ⟨z,hz,hsub,_⟩ := H.toSweep.winds_local hh hb hrot (hd'.2.symm ▸ hd) (hd'.1.symm ▸ ht) hNf
  obtain ⟨S,hS,hs⟩ := hz.loop hNg (fun v hv ha=>hz.outside (hsole v (hsub hv) ha ▸ hv))
  have hsur := H.toSweep.center (hs.trans hsub) hS (fun v hv=>hsole v (subset_closure hv))
  exact unpush hg w.eat (.inr ⟨S,hS,hsur⟩)

end Roots
end Chambers.Trine.Data