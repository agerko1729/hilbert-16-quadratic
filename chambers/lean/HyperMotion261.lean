import HyperFiber261

/-! The selected nodal representative varies continuously within
each open sign sector of the quartic parameters. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Duet.Hyper.Data
open Chambers.Chart
variable {w z : Data} {W : ℝ → Data} {t : ℝ}

structure ContinuousData (W : ℝ → Data) (t : ℝ) : Prop where
  k : ContinuousAt (fun t => (W t).k) t
  x : ContinuousAt (fun t => (W t).x) t
  y : ContinuousAt (fun t => (W t).y) t
  a : ContinuousAt (fun t => (W t).a) t
  r : ContinuousAt (fun t => (W t).r) t
  s : ContinuousAt (fun t => (W t).s) t

theorem ContinuousData.mid (h : ContinuousData W t) (hn : (W t).k ≠ 1) :
    ContinuousData (fun s => (W s).mid) t := by
  obtain ⟨hk,hx,hy,ha,hr,hs⟩ := h
  unfold Data.mid
  rcases lt_or_gt_of_ne hn with hm|hm
  · have he := hk.eventually_lt continuousAt_const hm
    have hv (L : Data → ℝ) :
        ContinuousAt (fun t => L {(W t) with r := -3*((W t).x+(W t).y)/4,s := (W t).x*(W t).y/2}) t →
          ContinuousAt (fun t => L (W t).mid) t := by
      intro hh
      apply hh.congr_of_eventuallyEq
      filter_upwards [he] with s hs
      rw [Data.mid,ite_eq_left hs]
    exact ⟨hv Data.k hk,hv Data.x hx,hv Data.y hy,hv Data.a ha,
      hv Data.r (by dsimp only; fun_prop),hv Data.s (by dsimp only; fun_prop)⟩
  have he := continuousAt_const.eventually_lt hk hm
  have hv (L : Data → ℝ) : ContinuousAt (fun t => L {(W t) with r := 0,s := 1}) t →
      ContinuousAt (fun t => L (W t).mid) t := by
    intro hh
    apply hh.congr_of_eventuallyEq
    filter_upwards [he] with s hs
    rw [Data.mid,ite_eq_right hs.not_gt]
  exact ⟨hv Data.k hk,hv Data.x hx,hv Data.y hy,hv Data.a ha,hv Data.r continuousAt_const,
    hv Data.s continuousAt_const⟩

theorem ContinuousData.nodes (h : ContinuousData W t) (hS : Shape (W t)) :
    ContinuousAt (fun t => (W t).chosen) t := by
  obtain ⟨hk,hx,hy,ha,hr,hs⟩ := h
  have hn := hS.ha
  have hn₂ := pow_ne_zero 2 hn
  have hj : ContinuousAt (fun t => (W t).make) t := by
    apply continuousAt_pi.mpr; intro i
    fin_cases i <;> simp [make,rect,j,d,e,c] <;> fun_prop (disch := assumption)
  have hp : ContinuousAt (fun t => (W t).p) t := hx.prodMk (ha.neg.div hx hS.hx)
  have hq : ContinuousAt (fun t => (W t).q) t := hy.prodMk (ha.neg.div hy hS.hy)
  have hu : ContinuousAt (fun t => (W t).choice) t := by
    rcases lt_or_gt_of_ne (mul_ne_zero hS.hx hS.hy) with hh|hh
    · have hm : ContinuousAt (fun t => Tilt.long (W t).make (W t).p (W t).q) t := by
        have hv : (W t).p.2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hn) hS.hx
        have hu : (W t).q.2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hn) hS.hy
        have hc : Continuous (fun x : Coeff × Plane => Tilt.need x.1 x.2) := by
          have htr : Continuous (fun x : Coeff × Plane => tr x.1 x.2) := by unfold tr; fun_prop
          exact (htr.abs.add (continuous_const.mul (Real.continuous_sqrt.comp Zeros.det_continuous))).add
            continuous_const
        exact ((hc.continuousAt.comp (hj.prodMk hp)).div hp.snd hv).sub
          ((hc.continuousAt.comp (hj.prodMk hq)).div hq.snd hu)
      apply hm.congr_of_eventuallyEq
      filter_upwards [(hx.mul hy).eventually_lt continuousAt_const hh] with s hs
      change (W s).x*(W s).y < 0 at hs
      rw [choice,ite_eq_left hs]
    have hm : ContinuousAt (fun t => Tilt.short (W t).make (W t).p (W t).q) t := by
      have hv : (W t).q.1-(W t).p.1 ≠ 0 := sub_ne_zero.mpr hS.hn
      have hu := sub_ne_zero.mpr hS.toSetup.ny
      have hi (i : Fin 12) : ContinuousAt (fun s => (W s).make i) t := continuousAt_pi.mp hj i
      have hX := hq.fst.sub hp.fst
      have hY := hq.snd.sub hp.snd
      exact ((((continuousAt_const.sub (hi 3)).mul hX).div hY hu).sub (hi 4)).sub (((hi 5).mul hY).div hX hv)
    apply hm.congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt (hx.mul hy) hh] with s hs
    change 0 < (W s).x*(W s).y at hs
    rw [choice,ite_eq_right hs.not_gt]
  have hc : Continuous (fun v : Coeff × ℝ => Tilt.move v.1 v.2) :=
    SaddleForm.left_cont continuous_fst (by unfold Tilt.matrix; fun_prop)
  exact hc.continuousAt.comp (f:=fun t => ((W t).make,(W t).choice)) (hj.prodMk hu)

theorem travel (hs : ∀ t ∈ Icc 0 1, Shape (W t)) (hc : ∀ t ∈ Icc 0 1, ContinuousData W t) :
    JoinedIn U (W 0).chosen (W 1).chosen := by
  have he : ContinuousOn (fun t => (W t).chosen) (Icc 0 1) :=
    fun t ht => ((hc t ht).nodes (hs t ht)).continuousWithinAt
  apply JoinedIn.ofLine he rfl rfl
  rintro _ ⟨t,ht,rfl⟩; exact (hs t ht).nodes.regular

theorem Shape.join_mid (h : Shape w) : JoinedIn U w.chosen w.mid.chosen := by
  have hc (t : ℝ) : ContinuousData (fiber w w.mid) t := by
    constructor <;> unfold fiber mix <;> fun_prop
  have hj := travel (fun t ht => h.collapse ht) (fun t _ => hc t)
  have h₁ : fiber w w.mid 0 = w := by simp [fiber,mix]
  have h₂ : fiber w w.mid 1 = w.mid := by unfold Data.mid; split_ifs <;> simp [fiber,mix]
  rwa [h₁,h₂] at hj

end Chambers.Duet.Hyper.Data
