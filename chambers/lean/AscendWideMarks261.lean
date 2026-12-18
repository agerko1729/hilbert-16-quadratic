import AscendFullStack261
import AscendFlightConvergence261

/-! The marked trace is the only possible finite degeneracy at a
bounded coefficient limit. A non-attracting middle return supplies
compactness even across hypothetical zeros on the left wing. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles
open ChamberFlightGap (lesser greater Clear)
open ChamberFlightConvergence (Returns)
open ChamberFlightRadius (euclid)
variable {p : Params} {b : Positive.Profile} {m : Plane}

theorem gap_larger (h : LargerSide p) : lesser true p < greater true p := by
  change p.γ< -p.k*p.C
  have hk : 0<p.k := sub_pos.mpr h.right
  have ht := h.theta
  rw [Saddle.theta_eq] at ht
  linarith only [(div_lt_iff₀ hk).mp (show p.γ/p.k< -p.C by linarith only [ht])]

theorem projection_larger (h : FullBox p b) (w : LargerSide p)
    {v : ℕ → Base} {m' : ℕ → Plane} (hv : Tendsto v atTop (𝓝 (base p)))
    (hm : Tendsto m' atTop (𝓝 m))
    (he : ∀ n, LargerSide (fit p (v n))) (hb : ∀ n, 0≤(fit p (v n)).β) (u : ∀ n, Stack (fit p (v n)) (m' n)) :
    Short p ∧ p.field.eval m=0 ∧ p.A≤m.2 := by
  let q (n : ℕ) := fit p (v n)
  choose B hB using fun n => (u n).full_box (he n) (hb n)
  have hc : ChamberPeriodicLimit.converges (fun n => (q n).field) p.field := by
    simpa only [ChamberPeriodicLimit.converges,Function.comp_def,original,q] using
      (fit_reg p).continuous.continuousAt.tendsto.comp hv
  have ev : Continuous (fun z : Base × Plane => (fit p z.1).field.eval z.2) := by
    simp only [fit,Params.field,Field.eval,Poly.eval];fun_prop
  have hzero : p.field.eval m=0 := by
    apply tendsto_nhds_unique (ev.continuousAt.tendsto.comp (hv.prodMk_nhds hm))
    exact tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (u n).low.zero.symm))
  have ha : p.A≤m.2 := le_of_tendsto_of_tendsto hv.fst_nhds hm.snd_nhds
    (Eventually.of_forall (fun n => ((u n).larger_mark (he n)).le))
  refine ⟨?_,hzero,ha⟩
  have soft : Soft p := by
    intro y hy
    have hc : Continuous (fun t : Base => (fit p t).R y) := by
      simp only [Params.R,Params.xNull,fit];fun_prop
    apply ge_of_tendsto (hc.continuousAt.tendsto.comp hv)
    filter_upwards [hv.fst_nhds.eventually (Ioi_mem_nhds hy.2)] with n hn
    exact ((u n).full_short (he n) (hb n) (hB n) y ⟨hy.1,hn⟩).le
  have hd := (h.cap_zero w soft hzero ha).2
  have hz : Clear true p m := fun _ _ hx ht => h.unique_zero w soft hzero ha ht hx
  choose G P r hG hs hr ht using fun n => middle (u n).mid ((u n).larger_slopes (he n) (hb n)).2.1.le
  have H : Returns q m' G true P r :=
    ⟨fun n => (u n).low.zero,hs,hG,hr,Eventually.of_forall ht⟩
  rcases ChamberFlightConvergence.sequence H hc hm ⟨w.pos,w.left,w.right⟩ hd (gap_larger w) hz with hf|hf
  swap
  · obtain ⟨_,_,_,_,L,_,J,_⟩ := hf
    obtain ⟨Q,x,hQ⟩ := J.returns
    exact fun _ hy => h.projection J.upper hQ (J.physical hQ).2 hzero ha J.enclosed hy
  intro y hy
  rcases lt_or_ge (N p y) 0 with hl|hl
  swap
  · exact h.short (by linarith [hy.1]) hy.2 hy.1.ne' hl
  have hg : Continuous (fun t : Base => N (fit p t) y) := by simp only [N,fit];fun_prop
  have hneg : ∀ᶠ n in atTop, N (q n) y<0 :=
    (hg.continuousAt.tendsto.comp hv).eventually (Iio_mem_nhds hl)
  have hp : 0<m.2-y := sub_pos.mpr (hy.2.trans_le ha)
  obtain ⟨n,hn,hyn,hh⟩ := (hneg.and ((hv.fst_nhds.eventually (Ioi_mem_nhds hy.2)).and
    (hf.2 (m.2-y) hp))).exists
  obtain ⟨z,hz,hzy⟩ := (hB n).reaches (hG n) (hr n) (ht n) ⟨hy.1,hyn⟩ hn
  have hdist := hh z hz
  have hsq := ChamberFlightRadius.euclid_sq (z-m)
  simp only [Prod.snd_sub] at hsq
  have lower : m.2-z.2 ≤ euclid (z-m) := by
    nlinarith only [hsq,sq_nonneg (z-m).1,ChamberFlightRadius.euclid_nonneg (z-m)]
  linarith only [lower,hzy,hdist]

end Chambers.Ascend
