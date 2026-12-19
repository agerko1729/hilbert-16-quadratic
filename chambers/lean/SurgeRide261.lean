import SurgeTrap261
import SurgeCheaper261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
namespace Sweep
open Chambers.Affine
variable {t:ℝ}
variable {u:Arc}
open Wheel.Wash
variable {G:Set Plane}
variable {y s:ℝ} {f:Coeff}
theorem advance (c:Carries f q C r m) {g:ℝ→Slice} (h₀:g 0=r)
    (ht:0<t) (hc:ContinuousOn g (Icc 0 t))
    (hh:∀u∈Ioc 0 t,∃n,(chart q C (g u)).SmallRegion ∧
      Corners.Loaded 2 (F q C (g u)) n ∧ K (g u)<n.2):g t∈trail f q C:=by
  have hu:=((convex_Icc (𝕜:=ℝ) 0 t).isPathConnected (nonempty_Icc.mpr ht.le)).joinedIn
    0 (left_mem_Icc.mpr ht.le) t (right_mem_Icc.mpr ht.le)
  have hd:Continuous (F q C):=continuous_iff_continuousAt.mpr (fun v=>(cont q C v).continuousAt)
  have hv:JoinedIn U (F q C (g 0)) (F q C (g t)):=by
    apply (hu.map (hd.comp_continuousOn hc)).mono
    rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
    rcases hz.eq_or_lt with he|he
    · subst z
      change F q C (g 0)∈U
      rw [h₀];exact c.loaded.live
    exact (hh z ⟨he,hz'⟩).choose_spec.2.1.live
  rw [h₀] at hv
  obtain ⟨n,hp,hn,hk⟩:=hh t ⟨ht,le_rfl⟩
  exact ⟨n,proveArea hp hn hk,hn,hk,c.joined.trans hv⟩
theorem Rail.ride (h:Rail q C y r m s) (c:Carries f q C r m) (hw:Wing q C r m y) (ht:t∈Ioc 0 s):
    move q C (r,t)∈trail f q C:=by
  refine advance (g:=fun u=>move q C (r,u)) c (begin c.area) ht.1 ?_ ?_
  · intro u hu
    exact ((moving (h u ⟨hu.1,hu.2.trans ht.2⟩).clear).comp_of_eq (stepD (r,u)).continuousAt rfl).continuousWithinAt
  intro u hu
  have he:u∈Ioc 0 s:=⟨hu.1,hu.2.trans ht.2⟩
  exact ⟨_,range_small c.area (h u (Ioc_subset_Icc_self he)).clear.long,h.loads c hw he,h.beyond c he⟩
end Sweep
open Sweep
theorem Trip.noWitness {f:Coeff} (w:Trip f q C r m) (hg:m∈(field (F q C r)).good):¬w.Witness:=by
  rintro ⟨y,hy,hw⟩
  obtain ⟨T,hT,h⟩:=corridor w.camp hy hg
  obtain ⟨t,hc,ht⟩:=((save w.camp.area).and (Ioo_mem_nhdsGT hT)).exists
  have hv:Clear q C (r,t):=(h.self_of_nhds t ⟨ht.1.le,ht.2.le⟩).clear
  have ha:ContinuousAt (fun u:Slice=>budget q (Sweep.move q C (u,t))) r:=
    (budget_cont q).continuousAt.comp_of_eq ((moving hv).comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl) rfl
  obtain ⟨i,⟨hh,hi⟩,hk⟩:=(((w.params.prodMk_nhds w.marks).eventually h).and hw |>.and
    (w.params.eventually (ha.eventually_lt_const hc))).exists
  exact hk.not_ge (w.camp.toMin.le _ (Rail.ride hh (w.haul i) hi ⟨ht.1,ht.2.le⟩))
end Chambers.Rock.Surge