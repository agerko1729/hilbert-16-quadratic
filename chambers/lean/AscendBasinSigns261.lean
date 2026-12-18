import AscendBasinStrong261
import AscendBasinEqual261
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles One.Stable Confinement
open FourCycles.Focus.General (D4 F4 mode order)
open Bautin (model)
variable {p : Params} {m : Plane} {x y z : ℝ}
theorem positive_test (hz : vel (model p) m=0) (ht : tr (model p) m=0) (hd : 0<det (model p) m)
    (hn : 0<Hopf.first (model p) m) (hu : 0<x) :
    ∃ L∈Ioo 0 x, 0<Confinement.delta p.field m L := by
  have h := Hopf.zeroTrace ht hd
  let a := Focus.General.mode (field (model p)) m
  have hs : 0<Focus.General.D4 a := by change 0<8*Focus.General.D4 a at hn; linarith
  let P := Focus.General.order h (Focus.General.F4 a) hs.ne'
  have hc : 0<P.c := by
    have hw := h.wpos
    exact mul_pos (by positivity) hs
  obtain ⟨r,hr,hh⟩ := Hopf.stable_test P h (mul_pos hc (show (0:ℝ)<1 by norm_num)) hu
  have hi := hh.self_of_nhds hz
  refine ⟨r,hr,?_⟩
  simpa [Hopf.displacement,model_field] using hi


theorem negative_pulse (h : Index p) (ha : 0<p.A) (he : p.field.eval m=0) (hy : 0<m.2)
    (hh : height p (base p)<0) (hx : y∈Ioo x z)
    (hr : ∀ r∈Icc x z,HasRay p.field m r) (h₁ : 0<δ p m x)
    (h₂ : δ p m y<0) (h₃ : 0<δ p m z) : ∃ L,Waves p m L x y z := by
  have hu : 0<p.α := by
    rw [Params.α,height_eq (h.range ha)]
    exact div_pos (neg_pos.mpr hh) (add_pos zero_lt_one ha)
  have ht : p.field.trace m≠0 := by
    intro ht
    rw [Params.mark_trace (h.range ha) hy he,Params.h,div_eq_zero_iff,mul_eq_zero] at ht
    have hA := sub_eq_zero.mp ((ht.resolve_right hy.ne').resolve_right (add_pos zero_lt_one hy).ne')
    have hz := congrArg Prod.snd he
    rw [p.field_eval] at hz
    change m.1*m.2+p.A/(1+2*p.q)=0 at hz
    have hv : m=(p.xNull p.A,p.A) := by
      refine Prod.ext ?_ hA
      rw [p.xNull_eq,eq_div_iff ha.ne']
      rw [hA] at hz
      simp only [div_eq_mul_inv,Params.t] at hz ⊢
      linarith only [hz]
    rw [hv,p.field_nullcline ha.ne'] at he
    have hf : p.R p.A=0 := congrArg Prod.fst he
    rw [height_eq (h.range ha)] at hf
    exact hh.ne hf
  obtain ⟨u,hu',hfix,_⟩ := find_cross false (f:=δ p m) hx.1
    (fun r h => ((hr r ⟨h.1,h.2.trans hx.2.le⟩).regular he).1.sub analyticAt_id) ⟨h₁.le,h₂.le⟩
  let H : Cross p m u := ⟨he,hy,hr _ ⟨hu'.1,hu'.2.trans hx.2.le⟩,sub_eq_zero.mp hfix⟩
  have hn := strong_orbit H.periodic he (horiz p) ht H.surrounds
  have hs : p.field.trace m<0 := by
    rcases Params.sign_of_upper_mark (h.range ha) hy ⟨_,hn⟩ with hw|hw|hw
    · exact hw.1
    · exact (ht hw.1).elim
    exact (hu.not_ge hw.2.le).elim
  obtain ⟨L,R,hL,hl,hR,he',_,hf⟩ := sink_window H hs (hr x ⟨le_rfl,(hx.1.trans hx.2).le⟩).pos hu'.1
  refine ⟨L,he,hy,hs,hl,hx.1,hx.2,?_,he',h₁,h₂,h₃⟩
  intro t ht
  rcases le_total t x with hv|hv
  · exact hf t ⟨hL.trans_le ht.1,hv.trans (hu'.1.trans hR.le)⟩
  exact hr t ⟨hv,ht.2⟩

namespace Peak
variable {p : Params} {E : ℝ} (h : Peak p E)

def arrival (n : ℕ) := (model (fit p (h.v n)),h.a n)
theorem tail_lands : Tendsto h.arrival tail (𝓝 (model h.chart,h.src)) :=
  ((fit_cont p).continuousAt.tendsto.comp h.near).prodMk_nhds h.src_lim
theorem origin_zero : vel (model h.chart) h.src=0 := (evalu _ _).symm.trans h.zero
theorem origin_det : 0<det (model h.chart) h.src :=
  by rw [←field_det,model_field];exact h.positive
theorem origin_trace (ht : h.chart.field.trace h.src=0) : tr (model h.chart) h.src=0 := (trace _ _).symm.trans ht

variable {h} (ht : h.chart.field.trace h.src=0)
include ht in
theorem contracts {R : ℝ} (hr : 0<R) {r : ℕ → ℝ} (ha : Tendsto r tail (𝓝 0))
    (hc : ∀ n, Cross (fit p (h.v n)) (h.a n) (r n)) :
    ∀ᶠ n in (tail:Filter ℕ), Set.range (hc n).L.z ∈ Chambers.Hopf.small (h.arrival n).1 (h.a n) R := by
  have ht := Chambers.Hopf.zeroTrace (h.origin_trace ht) h.origin_det
  obtain ⟨δ,hδ,hh⟩ := shrinks ht hr
  have hs : Continuous (fun w : Plane × ℝ => launch w.1 w.2) := by unfold launch;fun_prop
  have ha' : Tendsto (fun n => launch (h.a n) (r n)) tail (𝓝 h.src) := by
    have hk := (hs.tendsto (h.src,0)).comp (h.src_lim.prodMk_nhds ha)
    simpa [Function.comp_def,launch,show ((0,0):Plane)=0 from rfl] using hk
  filter_upwards [((Chambers.Hopf.params.tendsto _).comp h.tail_lands).eventually hh,
    ha'.eventually (Metric.ball_mem_nhds _ hδ)] with n hn hs
  simp only [Function.comp_apply,arrival,model_field,Flow.field_coefficients] at hn
  simp only [Chambers.Hopf.small,arrival,model_field]
  exact ⟨(hc n).periodic,hn (horiz _) (hc n).zero _ (hc n).periodic (hc n).surrounds
    ⟨_,(hc n).launch_mem,hs⟩⟩

include ht in
theorem Radii.survives (s : h.Radii) (hn : Chambers.Hopf.first (model h.chart) h.src≠0) :
    Cross h.chart h.src s.c := by
  have hz := Chambers.Hopf.zeroTrace (h.origin_trace ht) h.origin_det
  have hc : D4 (mode (field (model h.chart)) h.src)≠0 := right_ne_zero_of_mul hn
  obtain ⟨R,hR,hh⟩ := Chambers.Hopf.upper (order hz (F4 _) hc) hz h.origin_zero
  rcases s.mid with ⟨hm,_⟩|hm
  · have hl : s.l=0 := le_antisymm (s.lc.trans_eq hm)
      (s.low.elim (fun hr => hr.1.ge) (fun hr => hr.ray.pos.le))
    obtain ⟨n,h₁,h₂,h₃⟩ := ((h.tail_lands.eventually hh).and ((contracts ht hR (hl ▸ s.ll)
      (fun n => (h.nests n).low)).and (contracts ht hR (hm ▸ s.cc) (fun n => (h.nests n).mid)))).exists
    have he' : vel (h.arrival n).1 (h.arrival n).2=0 := (evalu _ _).symm.trans (h.nests n).low.zero
    have hu := Set.encard_le_one_iff_subsingleton.mp (h₁ he')
    exact (Last.separated (h.nests n).low (h.nests n).mid (h.nests n).lc.ne (hu h₂ h₃)).elim
  exact hm

end Peak
end Chambers.Ascend.Basin
