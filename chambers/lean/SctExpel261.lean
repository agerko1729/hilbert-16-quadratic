import SctAlone261

/-! Strict expansion in the signed-sink chart of high index. -/
open Set
noncomputable section
namespace Chambers.Sct
open FourCycles (DoubleParams Conjugacy ReturnAt Surrounds Field Params)
variable {m : Plane}

def Expels (F : Field) (a : Plane) :=
  ∀ H, Surrounds H a → ∀ P x, ReturnAt F H P x → 1<deriv P x

theorem Expels.clean {F : Field} (h : Expels F m) : Tests.Clean F m :=
  fun _ hG _ _ hP => (h _ hG _ _ hP).ne'

theorem Expels.pull {F H : Field} (u : Conjugacy F H)
    (hs : 0 < u.scale) (hc : ContDiff ℝ 3 u.map)
    (h : Expels H (u.map m)) : Expels F m := by
  intro G hs' P x hp
  obtain ⟨Q,hQ,he⟩ := u.returnAt hp hc
  rcases he with ⟨_,rfl⟩|⟨hv,_⟩
  · exact h _ (Conjugacy.surrounds_map u.map hs') _ _ hQ
  exact (hv.not_gt hs).elim

open FourCycles in
theorem Expels.subsingle {c : FourCycles.Perko.Chart} (h : Expels c.field m) (hm : 0<m.2) :
    (c.field.nest m).Subsingleton := by
  intro Γ hΓ Λ hΛ
  by_contra! hne
  obtain ⟨A⟩ := nest_annulus c.hor_T hΓ hΛ hne
  have he := hΓ.2.1
  let P := rayReturn c.field m
  let d := fun x : ℝ => P x - x
  have ha : P A.a = A.a := A.endpoint ⟨le_rfl,A.ab.le⟩ A.left
  have hb : P A.b = A.b := A.endpoint ⟨A.ab.le,le_rfl⟩ A.right
  have hd (x : ℝ) (hx : x ∈ Icc A.a A.b) : HasDerivAt d (deriv P x-1) x :=
    ((A.regular he hx).1.differentiableAt.hasDerivAt).sub (hasDerivAt_id' x)
  have hcross (x : ℝ) (hx : x ∈ Icc A.a A.b) (hh : d x=0) : 0 < deriv d x := by
    have hf : P x=x := sub_eq_zero.mp hh
    obtain ⟨L,⟨t,ht⟩,_,_⟩ := A.fixed_loop he hx hf
    have hG : c.field.PeriodicOrbit (range L.z) := ⟨L.z,L.ode,L.moves,⟨L.T,L.pos,L.per⟩,rfl⟩
    have hs : Surrounds (range L.z) m := by
      apply Perko.Chart.frame.projected_enclosed c.hor_T L he
      exact ⟨t,by simp [ht,launch]⟩
    have hx' := A.pos.trans_le hx.1
    have hr := Perko.Chart.ray_at he hm hx' hG ⟨t,ht⟩ (Perko.Chart.selfHit he hx' hG hs ⟨t,ht⟩)
    rw [(hd x hx).deriv]
    exact sub_pos.mpr (h _ hs _ _ hr)
  have H := Excursion.upcross (f:=d) A.ab (fun x hx => (hd x hx).differentiableAt)
    hcross (by simp [d,ha])
  simp [d,hb] at H

theorem below_repels {p : DoubleParams} (hp : p.regular) (hq : 0<p.q) (hk : p.q<1) (hl : 0<p.L)
    (he : p.field.eval m=0) (hy : 0<m.2) (ht : p.field.trace m<0) : Expels p.field m := by
  have ha : 0<p.A m.2 := by
    rw [ChamberInputs.Other.trace hp he hy,div_lt_iff₀ hy,zero_mul] at ht
    exact neg_neg_iff_pos.mp ht
  intro G hG P x hP
  obtain ⟨t,ht',z,hz,hper,e,hno,hder⟩ := hP.multiplier
  let L : FourCycles.Loop p.field := ⟨z,hz,⟨t/2,0,hno _ ⟨by linarith,by linarith⟩⟩,t,ht',hper⟩
  obtain ⟨s,g,_,hg⟩ := p.graph_of_upper hp L hy (e.symm ▸ hG) he
  have h' := DoubleParams.span_integral_eq s hno
  rw [hder,←Real.exp_zero,Real.exp_lt_exp]
  apply lt_of_lt_of_eq _ (hg.trans h')
  rcases mul_pos_iff.mp ha with h|h
  · exact g.high_repels_of_nonneg hp hq hk (sub_pos.mp h.2) hl.le
  exact g.low_repels hp hq hk (sub_neg.mp h.1)

theorem high_repels {p : Params} (hp : p.indefinite) (hq : 1/2≤p.q)
    (he : p.field.eval m=0) (hy : 0<m.2) (ht : p.field.trace m<0) : Expels p.field m := by
  intro G hs P x hr
  by_contra! hn
  have hv := p.saddleRange_of_cases (.inl hp)
  have hm : m∈p.field.marks :=
    ⟨G,Ascend.strong_orbit hr.1 he (FourCycles.Saddle.chart p).hor_T ht.ne hs⟩
  have hα : 0<p.α := by
    rcases Params.sign_of_upper_mark hv hy hm with h|h|h
    · exact h.2
    · exact (ht.ne h.1).elim
    exact (ht.not_gt h.1).elim
  have hu := (Tests.sides hv he hy hr.1 hs).1
  obtain ⟨_,_,d,he⟩ := FourCycles.Saddle.flights_of_return hv hu hr
  let v := d.paired hv
  have hh : v.e.duration≤v.i.duration := by
    rw [he,←Real.exp_zero,Real.exp_le_exp,sub_nonpos] at hn
    exact hn
  have hβ := lt_of_not_ge fun h => hh.not_gt (v.duration_order hp hα h)
  have H : FourCycles.Saddle.SinkRange p :=
    ⟨hp.1,hp.2.2.1,sub_pos.mpr hp.2.2.2,hα,FourCycles.Saddle.theta_pos p hp,hβ⟩
  exact (H.high (by linarith only [hq]) hh).1.not_ge hq

theorem Range.expels {c : RChart} (h : Range c) (hb : c.B<0 ∨ (0<c.B ∧ 1/2≤c.q))
    (he : c.field.eval m=0) (hy : 0<m.2) (ht : c.field.trace m<0) : Expels c.field m := by
  rcases hb with hb|⟨hb,hq⟩
  · by_cases hv : c.HasOrbit m
    swap;exact fun _ hs _ _ hr => (hv ⟨_,hr.1,hs⟩).elim
    obtain ⟨G,hG,hS⟩ := hv
    obtain ⟨w⟩ := h.neg_roots hb hy hG hS
    have hpos : 0< -c.B*w.r := mul_pos (neg_pos.mpr hb) w.hr
    have hc : ContDiff ℝ 3 w.change.map := by
      change ContDiff ℝ 3 (fun z : Plane => w.matrix.apply z+0)
      unfold FourCycles.Perko.Mat.apply;fun_prop
    apply Expels.pull w.change (inv_pos.mpr hpos) hc
    apply below_repels (h.reg w) h.pos h.small (h.score w) (w.change.equilibrium he)
    · rw [w.ordinate];exact div_pos hy w.hr
    rw [w.trace];exact div_neg_of_neg_of_pos ht hpos
  obtain ⟨w⟩ := h.pos_roots hb
  have hc : ContDiff ℝ 3 w.change.map := by
    change ContDiff ℝ 3 (fun z : Plane => w.matrix.apply z+0)
    unfold FourCycles.Perko.Mat.apply;fun_prop
  have hs : 0<w.change.scale := inv_pos.mpr (mul_pos hb w.hs)
  apply Expels.pull w.change hs hc
  apply high_repels (h.indefinite w) hq (w.change.equilibrium he) (Tests.Roots.mot w hy)
  rw [Tests.Roots.scalar];exact mul_neg_of_pos_of_neg hs ht

end Chambers.Sct
