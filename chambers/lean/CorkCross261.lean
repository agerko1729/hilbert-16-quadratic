import CorkCrew261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bowing.Crew
variable {a:Sheet} {r d:ℝ} (h:Crew a r)
include h
theorem unit:(sizes (fore a r 0) 0).2=1:=by
  have he:=(ahead h.hr 0).sizes_eq 0
  rw [act_zero,zero_add] at he;rw [he];exact h.cycle
theorem alive:occupied (fore a r 0) 0:=by rw [occupied_iff,h.unit];norm_num
theorem home:fore a r 0∈U:=(ahead h.hr 0).regular.mp h.regular
theorem speed (d:ℝ):tr (port a r d) 0=tr (fore a r d) 0:=by simpa [act_zero] using ((ahead h.hr d).eigenvalues 0).1
theorem frame (hd:d∈Icc 0 (endAt a r)):SimpleZeros (fore a r d) ∧ LeadingRegular (fore a r d):=by
  have hu:Lagoon.Block (port a r d):=(h.block hd).flip
  have hi:=(ahead h.hr d).inverse
  exact ⟨simple_push hi hu.simple,leading_of_good_infinity (Frames.transport hi hu.inf)⟩
theorem safe (hd:d∈Ioc 0 (endAt a r)):Safe (port a r d) 0:=by
  have hk:=h.frame (Ioc_subset_Icc_self hd)
  have hr:=spin h.side (h.balance (Ioc_subset_Icc_self hd)).2
  have he:=spin h.side (h.balance (left_mem_Icc.mpr h.hp.le)).2
  have hp (u:ℝ):0<det (fore a r u) 0:=h.side.good.pos.trans_eq (peg a r u).2.1.symm
  obtain ⟨G,hG,_,hS⟩:=h.alive
  have hg:=periodic_guard he (hp 0) hG.1 hS
  apply Safe.pull (ahead h.hr d).inverse
  simp only [act_zero,neg_zero,add_zero]
  intro K hK hs
  exact (contour h.side h.hr h.skew 0).separate (contour h.side h.hr h.skew d) hg (RegularRim.of_orbit hG.1)
    (hK.guard hr (hp d)) (fun _ hp=>hK.knots _ hp.1) h.home (hp 0) ((h.speed 0) ▸ h.trace h.hp) h.unit.le
    (Zeros.finite hk.2 hk.1) (fore_axis h.side h.hr d) (fore_axis h.side h.hr 0)
    (rearwards a r d) (mul_pos hd.1 (sub_pos.mpr h.hr)) hs
theorem clear (hd:d∈Ioc 0 (endAt a r)):¬circuit (port a r d):=
  (h.block (Ioc_subset_Icc_self hd)).flip.nocircuit (fun p hp he hf=>(h.far hd.1 p hp he hf).safe hf) (h.safe hd)
theorem forced (hd:d∈Ico 0 (endAt a r)):Tests.Forced (port a r d) 0:=by
  have hk:=h.frame (Ico_subset_Icc_self hd)
  have hr:=spin h.side (h.balance (Ico_subset_Icc_self hd)).2
  have he:=spin h.side (h.balance (left_mem_Icc.mpr h.hp.le)).2
  have hp (u:ℝ):0<det (fore a r u) 0:=h.side.good.pos.trans_eq (peg a r u).2.1.symm
  have hg:=(contour h.side h.hr h.skew 0).forced he h.home h.alive (hp 0) hr ((h.speed d) ▸ h.trace hd.2) (hp d)
    hk.1 hk.2 (mul_nonneg hd.1 (sub_nonneg.mpr h.hr.le)) (rearwards a r d)
  simpa only [act_zero,add_zero] using hg.push (ahead h.hr d)
theorem no_bad (hd:d∈Ioo 0 (endAt a r)):¬badFinite (port a r d):=by
  have hk:Lagoon.Block (port a r d):=(h.block (Ioo_subset_Icc_self hd)).flip
  rintro ⟨p,hp,he|⟨he,ht⟩⟩
  · exact hk.simple _ hp he
  rw [(h.only hd.1).only _ hp he ht] at ht
  exact (h.trace hd.2).ne' ht
theorem walks (hd:d∈Ioo 0 (endAt a r)) (hn:¬neutral (port a r d)):port a r d∈U:=
  (regular_iff _).mpr (fun e=>e.elim (h.no_bad hd) fun e=>e.elim (h.block (Ioo_subset_Icc_self hd)).flip.inf fun e=>e.elim hn (h.clear ⟨hd.1,hd.2.le⟩))
end Sheet.Bowing.Crew
end Chambers.Sct.Inlet
