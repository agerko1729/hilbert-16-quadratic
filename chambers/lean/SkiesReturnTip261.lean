import SkiesTip261

/-! Uniform step size for return to the starting eastern
parameters. The constants need only be positive. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Trim
open Chambers.Trine
variable {w : Data} {t T : ℝ}

theorem contEx (h : w.Roots) : ContinuousAt (fun i=>(data w i).excess) 0 := by
  obtain ⟨hk,hA,hB,hC,hv,hd⟩ : Data.Smooth (data w) 0 := (merge_cont h).path
  unfold Data.excess Data.phase Data.m Data.tilt₀ Data.N;fun_prop

theorem near_tip (h : w.Roots) (hw : w.Left) (ht : 1<T) (hg : ((data w 0).bent T).Large) :
    ∀ᶠ i in 𝓝 0, (data w i).B<(data w i).A/T^2 ∧ ((data w i).bent T).Large := by
  have hr := tip h hw
  obtain ⟨hk,hA,hB,hC,hv,hd⟩ : Data.Smooth (data w) 0 := (merge_cont h).path
  have hh := (sq_pos_of_pos (sub_pos.mpr hr.k)).ne'
  have ht' := sq_pos_of_pos (zero_lt_one.trans ht)
  have hp : ContinuousAt (fun i=>Data.floorV (data w i).k ((data w i).A/T^2)) 0 := by
    unfold Data.floorV;fun_prop (disch := assumption)
  rw [Data.Large,Data.bent_A] at hg
  filter_upwards [hB.eventually_lt (hA.div_const _) (hr.B.trans_lt (div_pos hr.A ht')),hp.eventually_lt hv hg] with i h₁ h₂
  refine ⟨h₁,?_⟩;rw [Data.Large,Data.bent_A];exact h₂

theorem uniformR (h : w.Roots) (hw : w.Left) (T : ℝ) :
    ∃δ>0,∀ᶠ i in 𝓝 0, (merge w i).Full → ∀t∈Icc 1 T, ∀u∈Icc 1 T,
      ∀j∈Ioc 1 (1+δ),(data w i).PassR t u j := by
  have hr := tip h hw
  have hs : Data.Smooth (data w) 0 := (merge_cont h).path
  let K := Icc (1:ℝ) T ×ˢ Icc (1:ℝ) T
  have hh : ∀ᶠ i:Plane in 𝓝 (0,1),∀v∈K,(merge w i.1).Full →
      (data w i.1).PassR v.1 v.2 i.2 := by
    have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
    apply hK.eventually_forall_of_forall_eventually
    intro v hv
    let i₀ : Plane×Plane := ((0,1),v)
    have ht := zero_lt_one.trans_le hv.1.1
    have hu := zero_lt_one.trans_le hv.2.1
    have hi : ContinuousAt (fun j:Plane×Plane=>j.1.1) i₀ := by fun_prop
    have hk := hs.k.comp_of_eq hi rfl
    have hA := hs.A.comp_of_eq hi rfl
    have hB := hs.B.comp_of_eq hi rfl
    have hC := hs.C.comp_of_eq hi rfl
    have hV := hs.v.comp_of_eq hi rfl
    have hF := (contEx h).comp_of_eq hi rfl
    have hT : ContinuousAt (fun j:Plane×Plane=>j.2.1) i₀ := by fun_prop
    have hU : ContinuousAt (fun j:Plane×Plane=>j.2.2) i₀ := by fun_prop
    have h₁ := hA.div (hT.pow 2) (pow_ne_zero _ ht.ne')
    have h₂ : ContinuousAt (fun j:Plane×Plane=>(data w j.1.1).fee j.2.1) i₀ :=
      (hF.div (hT.pow 3) (pow_ne_zero _ ht.ne')).min ((h₁.pow 2).add ((hk.mul (h₁.sub hB)).mul (h₁.sub hC)))
    have h₃ := (h₁.mul (hU.pow 2)).div hV hr.v.ne'
    have h₄ := (h₂.mul (hU.pow 2)).div (hV.pow 2) (pow_ne_zero _ hr.v.ne')
    have hJ : ContinuousAt (fun j:Plane×Plane=>j.1.2) i₀ := by fun_prop
    have ha : ContinuousAt (fun j:Plane×Plane=>(data w j.1.1).eastArg j.2.1 j.2.2 j.1.2) i₀ :=
      (hk.prodMk (h₃.prodMk h₄)).prodMk (hJ.prodMk (((hk.add continuousAt_const).div_const 2).prodMk h₄))
    have hO : TiltStep.Origin ((data w 0).eastArg v.1 v.2 1) :=
      ⟨hr.k,div_pos (mul_pos (div_pos hr.A (sq_pos_of_pos ht)) (sq_pos_of_pos hu)) hr.v,
       div_pos (mul_pos (hr.pos_fee ht) (sq_pos_of_pos hu)) (sq_pos_of_pos hr.v),rfl,rfl,rfl⟩
    have hP := TiltStep.uniform_east ha (hB.div hV hr.v.ne') ((ratio_cont h).comp_of_eq hi rfl) hO
      (show (data w 0).B/(data w 0).v=0 by rw [hr.B,zero_div]) ratio_zero
    filter_upwards [hP] with j hp hj
    have hm : (data w j.1.1).Roots := hj.roots _
    unfold Data.PassR
    rw [ratio_val hj.toOk,mul_div_right_comm]
    exact hp (div_pos hm.posB hm.v)
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨ε/2,half_pos hε,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with i hi h₁ t ht u hu j hj
  have hJ : dist j 1<ε := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hj.1)]
    linarith only [hj.2,hε]
  have hD : dist ((i,j):Plane) (0,1)<ε := max_lt hi hJ
  exact hb hD (t,u) ⟨ht,hu⟩ h₁
end Chambers.Skies.Trim