import CrowdSingleBench261
/-! Exclusion of all guards at a weak attractor with a
contracting saddle. The unmarked traces are checked separately. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine Wheel
variable {P : SecPair.Base} {f : Coeff} {s : Plane}

namespace Bench

theorem sound (hs : SimpleZeros f) (hi : ¬badInfinity f) (hl : leadingTag f=2)
    (ha : angularTag f=1) (hr : Rotor f) (hd : 0<det f 0) (hu : Full f)
    (hz : vel f s=0) (hv : det f s<0) (ht : tr f s<0) : Sound f := by
  have h := leading_of_good_infinity hi
  obtain ⟨p,hp⟩ := Zeros.branch_exists hz hv.ne
  have he := (continuousAt_id.prodMk hp.continuous).tendsto
  rw [hp.start] at he
  filter_upwards [Zeros.simple_persists h hs,good_infinity_persists hi,Zeros.leading_persists h,
    Hopf.angular_persists hi,hr.near,nearby h hs hd,hu.near hi hs,hp.solves,
    he.eventually (Zeros.det_continuous.continuousAt.eventually_lt_const hv),
    he.eventually (Zeros.tr_continuous.continuousAt.eventually_lt_const ht)]
    with k hs hi hl' ha' hr hd hu hz hv ht hplus huse
  obtain ⟨A,u,q,hA,hq,hb⟩ := huse
  intro G hG H hH
  by_contra hn
  have hh : Pair k := ⟨hs,hd.2,hr hplus.1,hplus.2,hi,ha'.trans ha,hl'.2.trans hl,hu,_,_,hG.1,hG.2,hH.1,hH.2,hn⟩
  obtain ⟨he,he'⟩ := Node.Elliptic.direct_tags hq hi hA
  have ho := Model.make (mt hq.inverse.infinity hi) (he.symm.trans hh.lead) (he'.symm.trans hh.unique)
  exact ht.not_gt (hh.positive_of hq hA ho hb hz hv)
end Bench

theorem Lobe.silent (w : Lobe P) (hd : P.d<0) (hf : P.first<0) : ∀K,¬Guard P.W K := by
  have he : tr P.W (1,0)<0 := by simpa [SecPair.Base.W,SecWeak.S,tr] using hd
  have hz := Bench.sound w.simple w.inf w.lead w.dir (SecWeak.rotor ..) w.mark.det w.full w.post.1 w.post.2 he
  rw [←P.value] at hf
  exact fun _ hK=>hz.no_wall hK w.simple w.mark.det (SecWeak.origin ..).2.1 w.inf w.lead w.dir hf

theorem Lobe.clean_of (w : Lobe P) (h : Clear P.W 0) (he : ∀K,¬Guard P.W K) : Hopf.Clean P.W 0 := by
  have hr : Rotor P.W := SecWeak.rotor ..
  refine ⟨hr.base,w.mark.det,(SecWeak.origin ..).2.1,w.simple,w.inf,?_,?_,fun _=>h.weak⟩
  · exact h.free w.inf w.dir w.simple w.full hr.base w.mark.det (fun _ hk _=>he _ (hk.guard hr w.mark.det))
  exact fun _ _ hz=>he _ (periodic_guard hr w.mark.det hz.projects (h.alone _ hz.projects))

theorem Lobe.chart_clear (w : Lobe P) (ha : 0<landing P) (hd : Dark P.W 0)
    (hb : (seen (1/P.u) P.W).g<0 → 0≤(seen (1/P.u) P.W).B) : Clear P.W 0 := by
  have h : Shoots P.W (1/P.u) (-P.x/P.u) (1,0) := ⟨w.at_zero,w.simple,w.full,w.post.1,w.post.2,
    fun z hz he=>w.solo z hz he.le,SecWeak.rotor ..,hd,w.mark⟩
  have hx := w.chart.depth_peg
  exact h.free (pos_of_mul_pos_left (hx.symm ▸ mul_pos (neg_pos.mpr w.chart.down) ha) w.dp.le) hb

theorem Lobe.offset_nonneg (w : Lobe P) (ha : 0<landing P) (hr : P.r≤0) : 0≤(seen (1/P.u) P.W).g := by
  apply nonneg_of_mul_nonneg_left _ w.dp
  rw [w.chart.offset_g]
  exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (mul_pos one_pos w.chart.high).le) hr) ha.le
theorem Lobe.front_clean (w : Lobe P) (ha : 0<landing P) (hr : P.r≤0) (hd : Dark P.W 0)
    (htrace : P.d<0) (hf : P.first<0) : Hopf.Clean P.W 0 :=
  w.clean_of (w.chart_clear ha hd (fun h=>((w.offset_nonneg ha hr).not_gt h).elim)) (w.silent htrace hf)
end Chambers.Fence.Crowd
