import AscendBasinLayer261

/-! Outward tilts of a saturated nest cannot encounter
a bounded saddle network with shared vertices. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Turn
open FourCycles Confinement
open Chambers.Wheel Chambers.Affine Lift
variable {p : Coeff} {K G : Set Plane} {r d : ℝ}

theorem pushes (h : Rotor p) (hp : 0<det p 0)
    (hg : (0:Plane)∈(field p).good) (hh : (field p).T (1,0)=0)
    (hr : r∈hits (field p) 0) :
    0<deriv (fun t => tippedGap p 0 (t,r)) 0 := by
  obtain ⟨G,hG,hP⟩ := hr.1.orbit hg.1 (sub_eq_zero.mp hr.2)
  have hx : launch 0 r∈G∩markRay 0 := hG.symm ▸ mem_singleton _
  have ha := periodic_inside hP.periodic hg hh hx.1
  have hu := periodic_guard h hp hP.periodic ha
  have hv (u : Plane) (hm : u∈G) : 0<FourCycles.wedge u ((tilted p 0).eval u) := by
    rw [origin,field_eval]
    exact hu.rim_spin hP.periodic hm
  have hz := hv _ hx.1
  have ht : 0<((tilted p 0).eval (launch 0 r)).2 := by
    apply pos_of_mul_pos_right _ hr.1.pos.le
    simpa [FourCycles.wedge,launch] using hz
  have hh := hP.periodic
  rw [←origin p] at hh hr hg
  exact tipped_increases hh hx.1 hv ht hg.1 hr.1 (sub_eq_zero.mp hr.2)

theorem followed {f : Coeff} (h : Guard f K) (hs : Separate f K) (hj : Follows p f K)
    (hp : Rotor p) (hd : 0<d)
    (hv : 0<det (Wheel.bias p (-2*d)) 0) (he : (zeros (Wheel.bias p (-d))).Finite)
    (hr : r∈hits (tilted p (-2*d)) 0) (hg : (0:Plane)∈(tilted p (-2*d)).good)
    (hc' : (field p).T (1,0)=0) :
    ∃ x∈hits (tilted p (-d)) 0,r≤x := by
  have hz (t : ℝ) : (tilted p t).eval 0=0 := by rw [tilted_eval,hp.base];simp
  obtain ⟨H,hH,hP⟩ := hr.1.orbit (hz _) (sub_eq_zero.mp hr.2)
  have hx : launch 0 r∈H∩markRay 0 := hH.symm ▸ mem_singleton _
  have hc := axis hc' (-d)
  have hm := periodic_inside hP.periodic hg (axis hc' _) hx.1
  have hb := periodic_guard (hp.biased _) hv hP.periodic hm
  have ht := hb.orbit_rim hP.periodic hx.1
  have hh := hj.contains h hs (by linarith : -2*d<0) hP.periodic hb
  have ho := hb.bias_exit hd
  rw [bias_add,show -2*d+d= -d by ring] at ho
  have hv : 0<spin (Wheel.bias p (-d)) (launch 0 r) := by
    rw [bias_spin,←bias_spin p (-2*d)]
    exact hb.rim_spin hP.periodic hx.1
  obtain ⟨h₁,h₂⟩ := hj.pulls h (neg_neg_of_pos hd)
  obtain ⟨G,hG,hk,hs⟩ := h.inlet_shell (hp.biased _) hb h₁ h₂ ho he (hh hx.1)
    (fun h => inner_ne h hx.1) hv
  obtain ⟨u,_,hu,hy⟩ := launches hG hs
  have hu' := disk_return hG hs (hz _) hc hu (hy true) _ ⟨hu,le_rfl⟩
  have hv := periodic_fixed hG hs (hz _) hc hu (hy true)
  refine ⟨u true,⟨hu',sub_eq_zero.mpr hv⟩,le_of_not_gt fun hlt => ?_⟩
  have hl : u true / r ∈ Ico 0 1 := ⟨(div_pos hu hr.1.pos).le,(div_lt_one hr.1.pos).mpr hlt⟩
  have he : (u true/r) • launch 0 r = launch 0 (u true) := by
    ext <;> simp [launch,div_mul_cancel₀ _ hr.1.pos.ne']
  exact hk (hy true) (he ▸ rim_inner ht hl)

theorem Saturated.forever {f : Coeff} (t : Saturated p) (h : Guard f K) (hs : Separate f K)
    (hr : Rotor p) (hj : Follows p f K)
    (hf : ∀ᶠ d in 𝓝 (0:ℝ),(zeros (Wheel.bias p d)).Finite) : False := by
  have hp : 0<det p 0 := (good_det t.good).trans_eq (field_det ..)
  have hb := pushes hr hp t.good t.hor t.high
  obtain ⟨a,ha,h₁,ha',_⟩ := track hr.base t.low t.up
  obtain ⟨b,hc,h₂,hb',_⟩ := track hr.base t.mid t.down
  obtain ⟨g,hg,h₃,hg',hv⟩ := track hr.base t.high t.rise.ne'
  have H : ∀ᶠ d in 𝓝 (0:ℝ), a d<b d ∧ b d<g d ∧ a d∈hits (tilted p d) 0 ∧
      b d∈hits (tilted p d) 0 ∧ g d∈hits (tilted p d) 0 ∧
      (zeros (Wheel.bias p d)).Finite ∧ (0:Plane)∈(tilted p d).good ∧ (tilted p d).trace 0≠0 := by
    filter_upwards [ha.continuousAt.eventually_lt hc.continuousAt (by rw [h₁,h₂];exact t.lc),
      hc.continuousAt.eventually_lt hg.continuousAt (by rw [h₂,h₃];exact t.cr),ha',hb',hg',hf,t.near] with d hl hm h₁ h₂ h₃ hv hw
    exact ⟨hl,hm,h₁,h₂,h₃,hv,hw⟩
  have hneg : Tendsto (fun d : ℝ => -d) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
  have hdbl : Tendsto (fun d : ℝ => -2*d) (𝓝 0) (𝓝 0) := by simpa using hneg.const_mul 2
  obtain ⟨d,hd,hh,hu,hv⟩ := (eventually_mem_nhdsWithin.and
    (((hneg.eventually H).and ((hdbl.eventually H).and (twice hg (hv t.rise hb)))).filter_mono
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))).exists
  obtain ⟨h₁,h₂,h₃,h₄,h₅,hf,hh,ht⟩ := hh
  obtain ⟨_,_,_,_,hx,_,hu,_⟩ := hu
  have hp := (good_det hu).trans_eq (field_det (Wheel.bias p (-2*d)) _)
  obtain ⟨u,hw,hlt⟩ := followed h hs hj hr hd hp hf hx hu t.hor
  exact no_four_hits hh (axis t.hor _) ht h₃ h₄ h₅ hw h₁ h₂ ((hv hd).trans_le hlt)
end Chambers.Ascend.Basin.Turn
