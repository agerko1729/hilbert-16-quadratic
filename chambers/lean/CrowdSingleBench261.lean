import CrowdDoubleSame261
import DuplexWeak261
/-! Weak guard obstruction for degree two, even at zero
quadratic tilt. Nearby generic radial perturbations suffice. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Bench
open Chambers.Affine Wheel
open Offset (Raw)
variable {f g : Coeff} {K : Set Plane} {p : Raw} {A : Matrix2} {u s : Plane}
structure Pair (f : Coeff) : Prop where
  simple : SimpleZeros f
  det : 0<Chambers.det f 0
  rotor : Rotor f
  trace : 0<tr f 0
  inf : ¬badInfinity f
  unique : angularTag f=1
  lead : leadingTag f=2
  full : Full f
  pair : Spoke.Pair f 0

namespace Pair
variable (h : Pair f)
include h
theorem at_mark : Tests.At f 0 := by
  obtain ⟨G,_,hG,h₀,_⟩ := h.pair
  exact ⟨h.rotor.base,h.det,.inr ⟨G,hG,h₀⟩⟩

theorem slope (k : Pushes A u f p.make) (hd : 0<determinant A) (hb : p.B≠0) :
    p.g<0 ∧ 0<p.B := by
  have ha := h.at_mark.push k
  have ht := h.trace.trans_eq (k.eigenvalues 0).1.symm
  have hy := rotor_high k hd h.rotor
  have he := Node.Elliptic.direct_tags k h.inf hd
  have ho := Model.make (mt k.inverse.infinity h.inf) (he.1.symm.trans h.lead) (he.2.symm.trans h.unique)
  have fail (hh : Tests.Clean (field p.make) (act A 0+u)) (hn : Tests.Narrow (field p.make) (act A 0+u)) : False :=
    h.pair.crowded h.rotor.base (Tests.Clean.unpush k hh) (Tests.Narrow.unpush k hn)
  rcases lt_trichotomy p.g 0 with hg|hg|hg
  · exact ⟨hg,(reversed_tilt ho hg (h.full.push k) ha hy ht).lt_of_ne' hb⟩
  · exact (fail (Tests.line_clean hg ho.lo.ne' ho.hi.ne hb ho.cp.ne ha.zero ht.ne')
      (Tests.line_narrow hg ho.lo.ne' ho.hi.ne hb ho.cp.ne ha.zero ht.ne')).elim
  have hs : Strict (field p.make) (act A 0+u) := by
    rcases lt_or_gt_of_ne hb with hb|hb
    · exact (ho.oval hg).neg_strict hb ha.zero hy ht
    exact strict (ho.oval hg) hb (h.full.push k) ha.zero hy ht.ne'
  have hn : Tests.Narrow (field p.make) (act A 0+u) := by
    rw [Tests.spec] at hs ⊢
    exact hs.subsingle hy
  exact (fail hs.clean hn).elim


end Pair
theorem Pair.positive_of {A : Matrix2} {u : Plane} (h : Pair f) (a : Pushes A u f p.make)
    (hA : 0<determinant A) (ho : Model p) (hB : p.B≠0) (hz : vel f s=0) (hd : Chambers.det f s<0) : 0<tr f s := by
  by_contra! hh
  obtain ⟨hg,hb⟩ := h.slope a hA hB
  have hv := h.at_mark.push a
  have hy := rotor_high a hA h.rotor
  have ht := h.trace.trans_eq (a.eigenvalues 0).1.symm
  have hs := Wheel.simple_push a h.simple
  have hf := h.full.push a
  let z := act A s+u
  have he : vel p.make z=0 := by rw [a.forward,hz,act_zero]
  have hu : Chambers.det p.make z<0 := (a.eigenvalues s).2.trans_lt hd
  have hk : 0<z.2 := by
    rcases lt_trichotomy z.2 0 with hh|hh|hh
    · exact (hg.not_gt (ho.forward hs hf hb.ne' hv hy ht he hu hh)).elim
    · have hw := (rectangular _).xy he
      change z.1*z.2= -p.g at hw
      rw [hh,mul_zero] at hw;linarith only [hw,hg]
    exact hh

  exact h.pair.crowded h.rotor.base ((mark_check ho hg.ne hB hf hv hy).pull a h.trace.ne' h.pair.forced) (Tests.Narrow.unpush a
    (ho.reverse_thin hs hg hb hv hy he hu hk ht ((a.eigenvalues s).1.trans_le hh)))


def Usable (f : Coeff) := ∃ (A : Matrix2) (u : Plane) (p : Raw),0<determinant A ∧ Pushes A u f p.make ∧ p.B≠0
def Sound (f : Coeff) := ∀ᶠg in 𝓝 f, g∈Hopf.plus → Usable g → noPair g

theorem Usable.pull (h : Usable g) (k : Pushes A 0 f g) (hd : 0<determinant A) : Usable f := by
  obtain ⟨M,m,p,hm,h,hb⟩ := h
  exact ⟨compose M A,act M 0+m,p,by rw [det_comp];exact mul_pos hm hd,k.comp h,hb⟩

open Node.Elliptic (horizontal_tilt shear_key trans push_tilt)
theorem cardinal (hz : f 9=0) (hi : ¬badInfinity f) : ∃ᶠ v in 𝓝 (0:Plane), Usable (Wheel.tilt f v) := by
  refine (horizontal_tilt hz hi).mono fun v hh=>?_
  have he : Wheel.tilt f v 9=0 := by simpa [Wheel.tilt] using hz
  obtain ⟨M,u,g,hd',hk,hr,_,_,hb⟩ := shear_key he hh
  exact ⟨M,u,unpack g,hd',by rwa [unpack_spec hr],hb⟩

theorem dense (hi : ¬badInfinity f) : ∃ᶠ v in 𝓝 (0:Plane), Usable (Wheel.tilt f v) := by
  obtain ⟨p,hp,he⟩ := has_root f
  let A := rotate p
  have hd := rotate_pos hp
  have hg := change_spec A 0 f hd.ne'
  have hz : change A 0 f 9=0 := rotate_spec hp he
  have hv := cardinal hz (mt hg.inverse.infinity hi)
  have hc : Continuous (Node.Elliptic.trans A) := by unfold Node.Elliptic.trans Wheel.slope;fun_prop
  have ht : Tendsto (Node.Elliptic.trans A) (𝓝 0) (𝓝 0) := by
    simpa only [show Node.Elliptic.trans A 0=0 by simp [Node.Elliptic.trans,Wheel.slope]] using hc.tendsto (0:Plane)
  apply ht.frequently
  exact hv.mono fun v h=>h.pull (push_tilt hg v) hd

theorem Sound.remove (h : Sound f) (hK : Guard f K) (hs : SimpleZeros f) (hd : 0<det f 0)
    (ht : 0≤tr f 0) (hi : ¬badInfinity f) (hl : leadingTag f=2) (ha : angularTag f=1)
    (hbirth : ∃ᶠ d in 𝓝[>] (0:ℝ), ∃ G, (field (bias f (2*d))).PeriodicOrbit G ∧ G ⊆ inner K) : False := by
  have hu := leading_of_good_infinity hi
  have hnear : ∀ᶠ g in 𝓝 f, Sound g ∧ LeadingRegular g ∧ leadingTag g=2 ∧ angularTag g=1 ∧
      ¬badInfinity g ∧ SimpleZeros g ∧ 0<det g 0 := by
    filter_upwards [eventually_eventually_nhds.mpr h,Zeros.leading_persists hu,Hopf.angular_persists hi,
      good_infinity_persists hi,Zeros.simple_persists hu hs, nearby hu hs hd] with g h he ha' hi hs hd
    exact ⟨h,he.1,he.2.trans hl,ha'.trans ha,hi,hs,hd.2⟩
  have h₁ : ∀ᶠ d in 𝓝[>] (0:ℝ), Sound (bias f d) ∧ LeadingRegular (bias f d) ∧
      leadingTag (bias f d)=2 ∧ angularTag (bias f d)=1 ∧ ¬badInfinity (bias f d) ∧
      SimpleZeros (bias f d) ∧ 0<det (bias f d) 0 := by
    simpa only [one_mul] using (bias_limit f 1).eventually hnear
  have h₂ := (bias_limit f 2).eventually (nearby hu hs hd)
  obtain ⟨d,⟨G,hG,hsub⟩,⟨h,hl,h₁,h₂',hi,hs',hd⟩,⟨_,hd'⟩,hp⟩ :=
    (hbirth.and_eventually (h₁.and (h₂.and self_mem_nhdsWithin))).exists
  change 0<d at hp
  have hv := (hK.strict_inner (mul_pos (by norm_num : (0:ℝ)<2) hp).ne' hG (hsub.trans subset_closure)).2
  have hg := periodic_guard (hK.toRotor.biased _) hd' hG hv
  have ht' : 0<tr (bias f d) 0 := by rw [bias_tr];linarith only [hp,ht]
  have hpair := two_tilt hK hp hg (RegularRim.of_orbit hG) hsub ht' hd hl hs'
  have he : Tendsto (Wheel.tilt (bias f d)) (𝓝 (0:Plane)) (𝓝 (bias f d)) := by
    simpa only [tilt_base] using (tilt_cont (bias f d)).tendsto 0
  obtain ⟨v,hv,hn,hh⟩ := ((dense hi).and_eventually (hpair.and (he.eventually h))).exists
  exact hn (hh ⟨((hK.toRotor.biased _).tilted _).base,(tilt_trace _ _).symm ▸ ht'⟩ hv)

theorem Sound.no_wall (ht : Sound f) (hK : Guard f K) (hs : SimpleZeros f)
    (hd : 0<det f 0) (hz : tr f 0=0) (hi : ¬badInfinity f) (hl : leadingTag f=2) (ha : angularTag f=1)
    (hf : Hopf.first f 0 < 0) : False := by
  apply ht.remove hK hs hd hz.ge hi hl ha
  apply Eventually.frequently
  filter_upwards [weak_birth hK.base hz hd (t:=2) (by linarith only [hf])
    ((inner_open hK.finiteSize.isClosed).mem_nhds hK.origin)] with d hd
  obtain ⟨G,hg,he⟩ := hd
  exact ⟨G,hg.1.1.1,he⟩

end Chambers.Fence.Crowd.Bench
