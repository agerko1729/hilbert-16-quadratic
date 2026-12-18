import CrowdAffineLimit261
import SpokePair261
import AscendPositive261

/-! Two strict trapping annuli force the reversed crowded side
with nonzero shear. Compare SpokeBands261. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine Wheel
open Offset (Raw)
variable {f g k : Coeff} {K H G : Set Plane} {p : Raw} {A : Matrix2} {u : Plane}

def postStable (f : Coeff) := ∃z,vel f z=0 ∧ det f z<0
theorem postStable.near (h : postStable f) : ∀ᶠg in 𝓝 f,postStable g := by
  obtain ⟨s,hs,hd⟩ := h
  obtain ⟨w,hw⟩ := Zeros.branch_exists hs hd.ne
  have hh := (continuousAt_id.prodMk hw.continuous).tendsto
  rw [hw.start] at hh
  filter_upwards [hw.solves,hh.eventually (Zeros.det_continuous.continuousAt.eventually_lt_const hd)]
    with g hg hd
  exact ⟨_,hg,hd⟩
structure Doubled (f : Coeff) : Prop where
  simple : SimpleZeros f
  det : 0<Chambers.det f 0
  rotor : Rotor f
  trace : 0<tr f 0
  inf : ¬badInfinity f
  unique : angularTag f=1
  lead : leadingTag f=2
  full : Full f
  post : postStable f
  bands : ∃ g k K H, Bands f g k K H

namespace Doubled
variable (h : Doubled f)
include h

theorem finite : (zeros f).Finite := Zeros.finite (leading_of_good_infinity h.inf) h.simple

theorem near : ∀ᶠ F in 𝓝 f, vel F 0=0 → Doubled F := by
  obtain ⟨g,k,K,H,hb⟩ := h.bands
  have hl := leading_of_good_infinity h.inf
  have hd : Continuous (fun F => Chambers.det F 0) := by unfold Chambers.det;fun_prop
  have hc : Continuous (fun F => tr F 0) := by unfold tr;fun_prop
  filter_upwards [Zeros.simple_persists hl h.simple,hd.continuousAt.eventually_const_lt h.det,
    h.rotor.near,hb.near h.rotor,hc.continuousAt.eventually_const_lt h.trace,
    good_infinity_persists h.inf,Hopf.angular_persists h.inf,Zeros.leading_persists hl,h.full.near h.inf h.simple,h.post.near]
      with F hs hd hr hb ht hi ha hl hu hp hF
  exact ⟨hs,hd,hr hF,ht,hi,ha.trans h.unique,hl.2.trans h.lead,hu,hp,_,_,_,_,hb hF⟩

theorem pair : Spoke.Pair f 0 := by
  obtain ⟨g,k,K,H,hb⟩ := h.bands
  obtain ⟨I,J,hI,hi,_,hJ,hj,_,hn⟩ := hb.forces h.rotor h.det h.trace h.finite
  exact ⟨I,J,hI,hi,hJ,hj,hn⟩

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

theorem chart (k : Pushes A u f p.make) (hd : 0<determinant A) : p.g<0 ∧ 0<p.B := by
  by_cases he : p.B=0
  swap;exact h.slope k hd he
  let M := inv A
  let v := -act M u
  have hv := det_inv_pos hd
  let G := fun s=>change M v (shear p s).make
  have ht : Tendsto G (𝓝[<] 0) (𝓝 f) := by
    have hc : ContinuousAt (change M v) p.make := change_contAt continuousAt_const continuousAt_const continuousAt_id hv.ne'
    rw [k.inverse.unique (change_spec _ _ _ hv.ne')]
    exact (hc.tendsto.comp (shear_limit p)).mono_left nhdsWithin_le_nhds
  obtain ⟨t,ht,hH⟩ := (eventually_mem_nhdsWithin.and (ht.eventually h.near)).exists
  have hp : Pushes M v (shear p t).make (G t) := change_spec _ _ _ hv.ne'
  have hm : vel (shear p t).make u=0 := by
    apply (Parity.shear_zero_iff p t u).mpr
    simpa [act_zero] using (h.at_mark.push k).zero
  have hz : vel (G t) 0=0 := by
    simpa [v,hm,act_zero] using hp.forward u
  have hb : (shear p t).B<0 := by simpa [shear,he] using ht
  exact (hb.not_gt ((hH hz).slope hp.inverse (det_inv_pos hv) hb.ne).2).elim

end Doubled
end Chambers.Fence.Crowd
