import DuplexBand261
import DuplexRatio261
import FourCycles.Shrinking

/-! A paired sink approaching an attracting weak focus
cannot lose a crossing at radius zero. A positive variation
at possible contacts yields a strict pulse on the sheet. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Port
open FourCycles (Params launch)
open FourCycles.One.Stable (Cross)
open Two (σ model spec)
open Ascend (vertex)
variable {p : Params} {m : Plane} {x : ℝ}

theorem Pair.all (v : Pair p m) (h : Strong p m) (hc : Cross p m x) : x=v.lo ∨ x=v.hi := by
  obtain ⟨b,hb,hd,_⟩ := v.domain h.toBay h.trace
  have ht : p.field.attractingFocus m := ⟨FourCycles.enclosed_good hc.surrounds hc.zero,h.trace⟩
  rcases lt_trichotomy x v.lo with hr|hr|hr
  · exact (ChamberInputs.DriveTest.no_three hb hd ht hc v.left v.right hr v.lt).elim
  · exact .inl hr
  rcases lt_trichotomy x v.hi with hs|hs|hs
  · exact (ChamberInputs.DriveTest.no_three hb hd ht v.left hc v.right hr hs).elim
  · exact .inr hs
  exact (ChamberInputs.DriveTest.no_three hb hd ht v.left v.right hc v.lt hs).elim

variable {q : ℕ → Params} {a : ℕ → Plane} {u : ℕ → ℝ} {l : Ultrafilter ℕ}
variable (h : Wall p) (hn : Port.first p<0)
    (hf : Tendsto (fun i => model (q i)) l (𝓝 (model p)))
    (hm : Tendsto a l (𝓝 (vertex p))) (hv : ∀i,Strong (q i) (a i))
include h hn hf hm hv
theorem Wall.resists (hc : ∀i,Cross (q i) (a i) (u i)) : ∃r,Tendsto u l (𝓝 r) ∧ Cross p (vertex p) r := by
  obtain ⟨n,he,_⟩ := h.ends
  obtain ⟨r,hr,⟨rfl,_⟩|hk⟩ := cross_limit he hf hm hc
  swap
  · exact ⟨r,hr,hk⟩
  have ht := Hopf.zeroTrace h.weak h.positive
  obtain ⟨R,hR,hall⟩ := Hopf.cubic h.zero h.weak h.positive hn.ne
  obtain ⟨δ,hδ,hh⟩ := FourCycles.Confinement.shrinks ht hR
  have hs : Continuous (fun w : Plane × ℝ => launch w.1 w.2) := by unfold launch;fun_prop
  have ha : Tendsto (fun i => launch (a i) (u i)) l (𝓝 (vertex p)) := by
    simpa [Function.comp_def,launch,show ((0,0):Plane)=0 from rfl] using
      (hs.tendsto (vertex p,0)).comp (hm.prodMk_nhds hr)
  have hm' := hf.prodMk_nhds hm
  obtain ⟨i,hi,hj,hk⟩ := ((hm'.eventually (hall R hR)).and
    ((((Hopf.params.tendsto _).comp hm').eventually hh).and (ha.eventually (Metric.ball_mem_nhds _ hδ)))).exists
  simp only [Function.comp_apply,spec,FourCycles.Flow.field_coefficients] at hj
  have hw : Set.range (hc i).L.z ∈ Hopf.small (model (q i)) (a i) R := by
    simp only [Hopf.small,spec]
    exact ⟨(hc i).periodic,hj (FourCycles.Confinement.horiz _) (hc i).zero _ (hc i).periodic (hc i).surrounds
      ⟨_,(hc i).launch_mem,hk⟩⟩
  rw [(hi ((Ascend.evalu _ _).symm.trans (hc i).zero)).1 (mul_pos_of_neg_of_neg (hv i).cold hn)] at hw
  exact hw.elim

theorem Wall.survival (v : ∀i,Pair (q i) (a i))
    (hk : ∀r,Two.Touch p (vertex p) r → Tendsto (fun i => (v i).lo) l (𝓝 r) →
      ∀ᶠ i in (l:Filter ℕ),0<σ p (vertex p) (v i).lo) : Pulse p := by
  obtain ⟨r,hr,h₁⟩ := h.resists hn hf hm hv (fun i => (v i).left)
  obtain ⟨s,hs,h₂⟩ := h.resists hn hf hm hv (fun i => (v i).right)
  have hy := le_of_tendsto_of_tendsto hr hs (Eventually.of_forall (fun i => (v i).lt.le))
  obtain ⟨L,hL,hlo⟩ := Ascend.negative_test h.zero h.weak h.positive hn h₁.ray.pos
  obtain ⟨R,hR,hhi,hall⟩ := Ascend.Last.right_window h₂ ⟨hL.1,hL.2.le.trans hy⟩ hlo.ne
  have hR' := hy.trans_lt hR
  have ha := (hL.2.trans hR').le
  have hh : σ p (vertex p) R<0 := by
    rcases lt_or_gt_of_ne hhi with hh|hh
    · exact hh
    have he : ∀z∈Icc L R,FourCycles.Confinement.HasRay (field (model p)) (vertex p) z := by rwa [spec]
    obtain ⟨hc,hg⟩ := uniform (w:=(model p,vertex p)) h.zero he
    have ht := hf.prodMk_nhds hm
    have hu := ht.eventually (hg.and (((hc _ (left_mem_Icc.mpr ha)).eventually_mem (Iio_mem_nhds hlo)).and
      ((hc _ (right_mem_Icc.mpr ha)).eventually_mem (Ioi_mem_nhds hh))))
    obtain ⟨i,⟨hi,hj,hk⟩,hx,hy⟩ := (hu.and ((hr.eventually (Ioi_mem_nhds hL.2)).and (hs.eventually (Iio_mem_nhds hR)))).exists
    obtain ⟨n,he',_⟩ := (hv i).ends
    have hz : Parity.hits (model (q i)) (a i)⊆Ioo L R := by
      change Ascend.hits (field (model (q i))) (a i)⊆_
      rw [spec]
      intro z hz
      rcases (v i).all (hv i) ⟨(hv i).zero,(hv i).high,hz.1,sub_eq_zero.mp hz.2⟩ with rfl|rfl
      · exact ⟨hx,(v i).lt.trans hy⟩
      exact ⟨hx.trans (v i).lt,hy⟩
    exact (Parity.raw_even he' zero_lt_one (hv i).cold ⟨L,R,⟨he'.top,hL.2.trans hR',hj,hi,hz⟩,hk⟩).elim
  have hp : ∃x∈Ioo L R,0<σ p (vertex p) x := by
    by_contra! he
    have hmax : IsLocalMax (σ p (vertex p)) r := by
      filter_upwards [Ioo_mem_nhds hL.2 hR'] with x hx
      exact (he x hx).trans_eq (sub_eq_zero.mpr h₁.fix).symm
    obtain ⟨i,hi,hj⟩ := ((hk r ⟨h₁,hmax.deriv_eq_zero⟩ hr).and (hr.eventually (Ioo_mem_nhds hL.2 hR'))).exists
    exact hi.not_ge (he _ hj)
  obtain ⟨x,hx,hp⟩ := hp
  simp only [Pulse,Peak,Hopf.displacement,spec]
  exact ⟨L,x,R,hx,hall,hlo,hp,hh⟩
end Chambers.Fence.Port