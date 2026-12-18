import SkiesReturnTip261

/-! The original compact disk controls all the later
western disks, including the tilt away from the limit. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Trim
open Chambers.Trine
variable {w : Data} {S : Set Plane}

theorem localW (h : w.Roots) (hw : w.Left) (q : ℝ×Plane) (ht : 1≤q.1) (hq : w.splitLine q.2<0) :
    ∀ᶠ j:ℝ×ℝ×Plane in 𝓝 (0,q), (merge w j.1).Full →
      (data w j.1).PassW j.2.1 {(merge w j.1).map j.2.2} := by
  have hr := tip h hw
  have hc := merge_cont h
  have hs : Data.Smooth (data w) 0 := hc.path
  let i₀ : ℝ×ℝ×Plane := (0,q)
  have hi : ContinuousAt (fun j:ℝ×ℝ×Plane=>j.1) i₀ := continuousAt_fst
  have hL : ContinuousAt (fun j:ℝ×ℝ×Plane=>j.2.1) i₀ := by fun_prop
  have hX : ContinuousAt (fun j:ℝ×ℝ×Plane=>j.2.2.1) i₀ := by fun_prop
  have hY : ContinuousAt (fun j:ℝ×ℝ×Plane=>j.2.2.2) i₀ := by fun_prop
  have hk := hs.k.comp_of_eq hi rfl
  have hA := hs.A.comp_of_eq hi rfl
  have hv := hs.v.comp_of_eq hi rfl
  have hF := (contEx h).comp_of_eq hi rfl
  have hp := neg_ne_zero.mpr hr.A.ne'
  have hB := (hs.B.comp_of_eq hi rfl).div hA.neg hp
  have hC := (hs.C.comp_of_eq hi rfl).div hA.neg hp
  have ha : ContinuousAt (fun j:ℝ×ℝ×Plane=>(data w j.1).westArg j.2.1) i₀ :=
    (hk.prodMk ((hv.div hA hr.A.ne').prodMk (hF.div (hA.pow 2) (pow_ne_zero _ hr.A.ne')))).prodMk
      (hL.prodMk continuousAt_const)
  have hx : ContinuousAt (fun j:ℝ×ℝ×Plane=>((merge w j.1).map j.2.2).1) i₀ := by
    simp_rw [midmap]
    exact (((hc.d.comp_of_eq hi rfl).mul hX).sub ((((hc.u.comp_of_eq hi rfl).mul
      continuousAt_const).mul continuousAt_const).mul hY)).add (hc.delta.comp_of_eq hi rfl)
  have hy : ContinuousAt (fun j:ℝ×ℝ×Plane=>((merge w j.1).map j.2.2).2) i₀ := by
    simp_rw [midmap]
    exact (hY.add (hc.e.comp_of_eq hi rfl)).div (hc.a.comp_of_eq hi rfl) (zero_ok h).ap.ne'
  let r := (data w 0).westArg q.1
  have hP : 0<TiltStep.p r := div_pos hr.v hr.A
  have hG : 0<TiltStep.F r := div_pos hr.X (sq_pos_of_pos hr.A)
  have hD : 0<TiltStep.E r := by
    have hk : 0<TiltStep.k r := zero_lt_one.trans hr.k
    have hl : 0<TiltStep.l r := zero_lt_one.trans_le ht
    unfold TiltStep.E TiltStep.pn TiltStep.Fn;rw [show TiltStep.m r=0 from rfl,mul_zero,add_zero];positivity
  have hN := div_pos_of_neg_of_neg (map_tip h hw q.2 hq) (neg_neg_of_pos hr.A)
  have hh := TiltStep.surround (n:=fun j=>j.2.1+1) (s:=fun _=>1) ha (hL.add continuousAt_const) hB hC
    (hx.div hA.neg hp) (hA.neg.mul hy) continuousAt_const hD.ne'
    (show (data w 0).B/(-(data w 0).A)=0 by rw [hr.B,zero_div])
    (show (data w 0).C/(-(data w 0).A)=0 by rw [hr.C,zero_div])
    (fun u z hd _=>TiltStep.west_pos (r:=r) hr.k hP hG ht rfl rfl hN hd)
  filter_upwards [hh] with j hj hn x hx' hNe
  rw [mem_singleton_iff] at hx'
  subst x
  rw [TiltStep.west_pt] at hNe
  exact hj (TiltStep.offMark (neg_ne_zero.mpr hn.toOk.Ap.ne') hNe)

theorem uniformW (h : w.Roots) (hc : Binest.Circle w.f w.p S) (T : ℝ) :
    ∀ᶠ i in 𝓝 0, (merge w i).Full → ∀t∈Icc 1 T,(data w i).PassL t := by
  have hl : w.Left := .inr ⟨S,hc.orbit,hc.around⟩
  let K := Icc (1:ℝ) T ×ˢ Binest.Disk w.p S
  have hK : IsCompact K := isCompact_Icc.prod (disk_compact hc)
  have hh : ∀ᶠ i in 𝓝 0,∀q∈K, (merge w i).Full → (data w i).PassW q.1 {(merge w i).map q.2} :=
    hK.eventually_forall_of_forall_eventually (fun q hq=>localW h hl q hq.1.1 (h.west_disk hc hq.2).2.2)
  filter_upwards [hh] with i hi hI t ht
  let r := merge w i
  rcases lt_or_ge r.w.excess r.bound with he|he
  · obtain ⟨L,hL,hL'⟩ := hI.retains hc he
    refine .inr ⟨L,hL,?_⟩
    intro x hx hn
    obtain ⟨y,hy,rfl⟩ := hL' hx
    exact hi (t,y) ⟨ht,hy⟩ hI _ (mem_singleton _) hn
  left
  change r.progress.d=0
  rw [progress,drop,min_eq_right he,hI.rateW,sub_self,mul_zero]
end Chambers.Skies.Trim