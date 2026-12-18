import DuplexJourney261

/-! Access from the actual strong representatives given by
a small simultaneous detuning. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Dual.Tied
open Chambers.Affine ChamberDoublePlane
variable {s a b c t : ℝ}

def joint (a b c t : ℝ) : TraceWall.S := (move a b c t,0,second)
theorem initial (a b c : ℝ) : joint a b c 0 = point (a,b,c) := by
  simp [joint,point,move,F,Double.secant]
theorem joint_cont (a b c : ℝ) : Continuous (joint a b c) := by
  have h : Continuous (move a b c) := by
    apply continuous_pi;intro j;fin_cases j <;> simp [move] <;> fun_prop
  exact h.prodMk continuous_const
theorem strong (ha : 1<a) (ht : 0<t) (hg : move a b c t ∈ U) : joint a b c t∈wall := by
  obtain ⟨hz,hz',hu,hu'⟩ := traces_move a b c t
  change TraceWall.Wall (move a b c t) 0 second 1 (-1)
  refine ⟨simple_of_mem hg,fun hh => no_event hg (.inr (.inl hh)),TraceWall.fair_of_mem hg,
    ⟨hz,by rw [hu,one_mul];exact ht.le,by simp [move,det],one_ne_zero⟩,
    ⟨hz',by rw [hu',neg_mul_neg,one_mul];exact ht.le,?_,by norm_num⟩,by simp [second,Prod.ext_iff],?_⟩
  · simp [second,move,det];linarith only [ha]
  intro q hq
  exact (no_event hg (.inl ⟨q,hq.1,.inr hq.2⟩)).elim

theorem launches (h : (a,b,c)∈ChamberDoublePlane.canonical) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Access (move a b c t) (a,b,c) := by
  obtain ⟨ha,hs,_,_⟩ := conditions.mp h
  have hg := births ha hs (entirety h)
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), 0<t → move a b c t∈U :=
    eventually_nhdsWithin_iff.mp (hg.mono (fun _ hk => hk.1))
  obtain ⟨δ,hδ,hf⟩ := Metric.eventually_nhds_iff.mp ht
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds,hg] with t ht he hq
  change 0<t at ht
  refine ⟨joint a b c t,JoinedIn.refl hq.1,?_⟩
  rw [←initial a b c]
  have hp := ((convex_Icc (𝕜:=ℝ) 0 t).isPathConnected (nonempty_Icc.mpr ht.le)).image (joint_cont a b c)
  apply (hp.joinedIn _ (mem_image_of_mem _ (right_mem_Icc.mpr ht.le)) _
    (mem_image_of_mem _ (left_mem_Icc.mpr ht.le))).mono
  rintro _ ⟨u,hu,rfl⟩
  rcases hu.1.eq_or_lt with heq|hl
  · rw [←heq,initial];exact good h
  exact strong ha hl (hf (by rw [Real.dist_eq,sub_zero,abs_of_pos hl];exact hu.2.trans_lt he) hl)

theorem sample {a b c : ℝ} {q : Profile} (h : Test a b c q) (he : Dual.sign q = s) :
    ∃ y : Fields s, Access y (a,b,c) ∧ Hopf.row y = (q,2,1) ∧ (0 < test y ↔ 0 < b) := by
  have hh := launches (conditions.mpr ⟨h.sec,h.sign,h.inf,h.data.1⟩)
  obtain ⟨t,hu',hu,ht,_,hc,hq,hn,hn'⟩ := (hh.and h.near).exists
  let f := move a b c t
  have hs : sigma f = s := (congrArg Dual.sign hq).trans he
  have hsize : sizes (center f 0) 0 = (2,1) := (sizes_center ht).symm.trans hn
  have hj := center_joined hu ht
  have hm : center f 0 ∈ Fields s := by
    refine ⟨hj.target_mem,(sigma_joined hj).symm.trans hs,
      center_spec (traces_move a b c t).1 ht,hc.center ht,?_,?_⟩
    · exact occupied_iff.2 (by rw [hsize]; norm_num)
    rw [hsize]
    norm_num [unequalCounts]
  let y : Fields s := ⟨_,hm⟩
  have hr : Hopf.row y = (q,2,1) :=
    Prod.ext ((profile_eq (mk_eq_of_joined hj.joined_subtype)).symm.trans hq) hsize
  let k := (tr f 0)⁻¹
  have hk : 0 < k := inv_pos.mpr ht
  have hy : y.val = k • f := by simp [y,k,Affine.center,change_id]
  have hs' : sizes y.val second = (2,1) := by
    rw [hy,←sizes_scale hk.ne']
    exact hn'
  have hother : other y = second :=
    other_eq y (by simp [second,Prod.ext_iff]) (occupied_iff.2 (by rw [hs']; norm_num))
  have htest : test y = k^4*b := by
    rw [test,hother,hy]
    simp [ang,act,jac,hom,f,move,second]
    ring
  exact ⟨y,hu'.prepend hj.symm,hr,by rw [htest,mul_pos_iff_of_pos_left (pow_pos hk _)]⟩

end Chambers.Dual.Tied

