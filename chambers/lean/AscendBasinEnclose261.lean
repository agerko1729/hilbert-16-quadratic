import AscendBasinTurn261

/-! Two nested negative biases force an additional
horizontal return outside the stronger bias orbit. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Turn
open FourCycles Confinement
open Chambers.Wheel Chambers.Affine Lift
variable {p : Coeff} {K G : Set Plane} {r d : ℝ}

theorem interior (h : Guard p K) (hd : d<0) (hp : (tilted p d).PeriodicOrbit G)
    (hx : (G∩inner K).Nonempty) : G⊆inner K := by
  obtain ⟨z,T,hz,hK⟩ := Lift.of_periodic hp
  rw [←Wheel.lift_eq hK] at hx ⊢
  obtain ⟨_,⟨t,rfl⟩,hi⟩ := hx
  rintro _ ⟨s,rfl⟩
  obtain ⟨a,ha,he⟩ := hz.periodic.exists_mem_Ico hz.pos s t
  have hm := h.run_fwd hz.toTrajectory hd (hz.interior t) hi ha.1
  simpa [←he] using hm

theorem annular (h : Guard p K) (hd : 0<d)
    (hv : 0<det (Wheel.bias p (-2*d)) 0) (he : (zeros (Wheel.bias p (-d))).Finite)
    (hr : r∈hits (tilted p (-2*d)) 0) (hl : launch 0 r∈inner K)
    (hc : (tilted p (-d)).T (1,0)=0) :
    ∃ x∈hits (tilted p (-d)) 0,r≤x := by
  have hz (t : ℝ) : (tilted p t).eval 0=0 := by rw [tilted_eval,h.base];simp
  obtain ⟨H,hH,hP⟩ := hr.1.orbit (hz _) (sub_eq_zero.mp hr.2)
  have hx : launch 0 r∈H∩markRay 0 := hH.symm ▸ mem_singleton _
  have hh := interior h (by linarith : -2*d<0) hP.periodic ⟨_,hx.1,hl⟩
  have hm := (h.strict_inner (by linarith : -2*d ≠ 0) hP.periodic (hh.trans subset_closure)).2
  have hb := periodic_guard (h.toRotor.biased _) hv hP.periodic hm
  have ht := hb.orbit_rim hP.periodic hx.1
  obtain ⟨G,hG,hs,hk⟩ := h.annular_orbit hd hb hh he
  obtain ⟨u,_,hu,hy⟩ := launches hG hs
  have hu' := disk_return hG hs (hz _) hc hu (hy true) _ ⟨hu,le_rfl⟩
  have hv := periodic_fixed hG hs (hz _) hc hu (hy true)
  refine ⟨u true,⟨hu',sub_eq_zero.mpr hv⟩,le_of_not_gt fun hlt => ?_⟩
  have hl : u true / r ∈ Ico 0 1 := ⟨(div_pos hu hr.1.pos).le,(div_lt_one hr.1.pos).mpr hlt⟩
  have he : (u true/r) • launch 0 r = launch 0 (u true) := by
    ext <;> simp [launch,div_mul_cancel₀ _ hr.1.pos.ne']
  exact hk (hy true) (he ▸ rim_inner ht hl)

theorem no_four_hits {f : Field} {m : Plane} {x y z w : ℝ}
    (hg : m∈f.good) (hc : f.T (1,0)=0) (ht : f.trace m≠0)
    (hx : x∈hits f m) (hy : y∈hits f m) (hz : z∈hits f m) (hw : w∈hits f m)
    (hl : x<y) (hm : y<z) (hu : z<w) : False := by
  have he : ({x,y,z} : Set ℝ).encard=3 :=
    Set.encard_eq_three.mpr ⟨_,_,_,hl.ne,(hl.trans hm).ne,hm.ne,rfl⟩
  have hh : w∉({x,y,z} : Set ℝ) := by simp [(hl.trans (hm.trans hu)).ne',(hm.trans hu).ne',hu.ne']
  have ha : {w,x,y,z}⊆hits f m := by simp [insert_subset_iff,hx,hy,hz,hw]
  have hc := (encard_mono ha).trans ((hit_count hg hc ht).trans ((theorem_1_1 f).1 m))
  rw [encard_insert_of_notMem hh,he] at hc
  norm_num at hc

end Chambers.Ascend.Basin.Turn
