import DuplexRange261

/-! Connect equal-stability Hopf fibers over the two open half spaces. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Branch
open Binest.Simul (mix blending start finish higher above below)
variable {v k A m r u t : ℝ} {z : Base}

def pair (v k A m r u : ℝ) : TraceWall.S := (wall v k A m r u,(1,0),(-1,0))
def place (v k : ℝ) (z : Base) (u : ℝ) := pair v k (width z u) z.2.1 z.2.2 u
abbrev target := TraceWall.locus 1 1

theorem Range.trace (w : Range A m r u) (hv : 0<v) (hk : 0<k) :
    0<tr (wall v k A m r u) (-1,0) := by
  rw [wall,trace₂]
  exact mul_pos (mul_pos (mul_pos (by norm_num) hv) hk) w.other

theorem Range.first_neg (w : Range A m r u) (hv : 0<v) (hk : 0<k) :
    Hopf.first (wall v k A m r u) (1,0)<0 := by
  rw [wall,Branch.first hv hk (zero_lt_one.trans w.width).ne']
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos (mul_pos hv hk)) w.first

theorem Range.clean (w : Range A m r u) (hv : 0<v) (hk : 0<k) : Hopf.Clean (wall v k A m r u) (1,0) := by
  have ha : angularTag (wall v k A m r u)=1 := by
    change (if 0<delta (wall v k A m r u) then 3 else 1)=1
    rw [ite_eq_right (w.neg hv hk).not_gt]
  exact (w.full hv hk).clean ha (trace₁ _ _ _ _ _ _) (w.trace hv hk) (w.first_neg hv hk)

theorem Range.member (w : Range A m r u) (hv : 0<v) (hk : 0<k) : pair v k A m r u∈target := by
  have hh := w.clean hv hk
  have hc : TraceWall.Fair (wall v k A m r u) := by
    apply TraceWall.fair hh.simple hh.infinite (by rintro ⟨z,T,hz,_⟩;exact hh.no_orbit _ _ hz) hh.nocircuit
    intro p hp
    rw [hh.only p hp.1 hp.2.1 hp.2.2]
    exact (w.first_neg hv hk).ne
  exact (w.full hv hk).trace (by norm_num) hh.trace.ge (mul_nonneg zero_le_one (w.trace hv hk).le) one_ne_zero hc

theorem step {V K U : ℝ → ℝ} {Z : ℝ → Base}
    (hV : Continuous V) (hK : Continuous K) (hZ : Continuous Z) (hU : ∀ t∈unitInterval,ContinuousAt U t)
    (h : ∀ t∈unitInterval,0<V t ∧ 0<K t ∧ range (Z t) (U t)) :
    JoinedIn target (place (V 0) (K 0) (Z 0) (U 0)) (place (V 1) (K 1) (Z 1) (U 1)) := by
  let G := fun t => place (V t) (K t) (Z t) (U t)
  have hk : ContinuousOn G unitInterval := by
    intro t ht
    have hw := (h t ht).2.2
    have hn : (Z t).2.2≠0 := hw.skew
    have ht := hU t ht
    have hA : ContinuousAt (fun s => width (Z s) (U s)) t := by
      unfold width
      rcases lt_or_gt_of_ne hn with hh|hh
      · apply ((continuousAt_const (y:=(1:ℝ))).add hZ.fst.continuousAt).congr_of_eventuallyEq
        filter_upwards [hZ.snd.snd.continuousAt.eventually_lt_const hh] with s hs
        simp [hs.not_gt]
      apply (ht.sub hZ.fst.continuousAt).congr_of_eventuallyEq
      filter_upwards [hZ.snd.snd.continuousAt.eventually_const_lt hh] with s hs
      simp [hs]
    have ha := (zero_lt_one.trans hw.width).ne'
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.prodMk _ continuousAt_const
    apply continuousAt_pi.mpr
    intro i;fin_cases i <;> simp [wall,F,Pair.form,P] <;> fun_prop (disch := exact ha)
  apply JoinedIn.ofLine hk rfl rfl
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨hv,hk,hu⟩ := h s hs
  exact hu.member hv hk

theorem climb (hw : range z u) (hv : 0<v) (hk : 0<k) (ht : u≤t) :
    JoinedIn target (place v k z u) (place 1 1 z t) := by
  have he := step (blending v 1) (blending k 1) (continuous_const (y:=z))
    (fun _ _ => (blending u t).continuousAt)
    (fun s hs => ⟨above hv zero_lt_one hs,above hk zero_lt_one hs,lifted hw (higher ht hs)⟩)
  simpa only [start,finish] using he

theorem summit (hw : range z u) (hz : valid z) (hv : 0<v) (hk : 0<k) :
    JoinedIn target (place v k z u) (place 1 1 z (roof z)) :=
  (climb hw hv hk (le_max_left u (roof z))).trans
    (climb (ceiling hz) zero_lt_one zero_lt_one (le_max_right u (roof z))).symm
end Chambers.Twin.Branch