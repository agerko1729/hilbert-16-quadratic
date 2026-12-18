import AscendPocketFollow261
import AscendUpperPast261
import AscendMidTight261

/-! Upper escape is impossible at a strong dual maximum.
A bounded middle crossing and a positive exterior test
produce a uniform strict decrease of the forcing constant. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.WideLast
open FourCycles One.Stable Motion
open Confinement (HasRay)
open Bautin.Sky (Flight)
variable {p : Params} {E : ℝ} {h : WideLast p E} {c : ℝ}

theorem no_light (hp : LargerSide p) (hd : h.Dual) (ht : 0<h.chart.field.trace h.src)
    (hc : Cross h.chart h.src c) (hs' : Tendsto (fun n => (h.nests n).c) tail (𝓝 c)) :
    ¬PastSign h.chart h.src c := by
  rintro ⟨R,hR,hret,hpos⟩
  obtain ⟨a,ha,hs,ha',ha''⟩ := h.graph
  obtain ⟨L,hL,hl⟩ := exists_between hc.ray.pos
  have hh (y : ℝ) (hy : y∈Icc L R) : HasRay h.chart.field h.src y := by
    rcases le_total y c with e|e
    · exact Confinement.disk_return hc.periodic hc.surrounds hc.zero (Confinement.horiz _) hc.ray.pos hc.launch_mem
        y ⟨hL.trans_le hy.1,e⟩
    exact hret y ⟨e,hy.2⟩
  let x := (c,h.u)
  have hD : AnalyticAt ℝ (h.D a) x := (physical ha hs hc.ray).1
  obtain ⟨s,hv⟩ : ∃ s : ℝ, col (h.D a) (s • rad-bias) x<0 := by
    by_cases hr : col (h.D a) rad x=0
    · have hb : 0<col (h.D a) bias x := push ha hs hc hr
      exact ⟨0,by simpa [col] using neg_neg_of_pos hb⟩
    refine ⟨(col (h.D a) bias x-1)/col (h.D a) rad x,?_⟩
    simp only [col,map_sub,map_smul,smul_eq_mul] at hr ⊢
    rw [div_mul_cancel₀ _ hr]
    linarith
  let v := s • rad-bias
  have he (z : Point × ℝ) : (glide v z).2=dropJ z.1.2 z.2 := by
    ext <;> simp [glide,v,bias,rad,dropJ,sub_eq_add_neg]
  have hneg : 0<col (fun w => -h.D a w) v x := by
    unfold col
    rw [hD.differentiableAt.hasFDerivAt.fun_neg.fderiv]
    exact neg_pos.mpr hv
  have htr : ∀ᶠ v in 𝓝 h.u, 0<(fit p v).field.trace (a v) := by
    have hu : ContinuousAt (fun v => (fit p v).field.trace (a v)) h.u := by
      have hv := hs.continuousAt
      simp only [fit,Params.field,Field.trace,Poly.dx,Poly.dy]
      fun_prop
    exact hu.eventually_mem (Ioi_mem_nhds (by rw [ha];exact ht))
  have hr : ∀ᶠ v in 𝓝 h.u, 0<Confinement.delta (fit p v).field (a v) R := by
    have hg : ContinuousAt (fun v => Confinement.delta (fit p v).field (a v) R) h.u :=
      (physical ha hs (hret R ⟨hR.le,le_rfl⟩)).1.continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)
    exact hg.eventually_mem (Ioi_mem_nhds (by rw [ha];exact hpos))
  have hpos : 0<(a h.u).2 := by rw [ha];exact h.upper
  have hgood : ∀ᶠ w in 𝓝 x, h.D a w<0 → dips p w.2 := by
    filter_upwards [continuousAt_snd.eventually htr,continuousAt_snd.eventually ha',
      continuousAt_snd.eventually (hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds hpos)),
      continuousAt_fst.eventually_mem (Ioo_mem_nhds hl hR),
      continuousAt_snd.eventually (returns ha hs hh),continuousAt_snd.eventually hr] with w ht he hy hx hh hr hg
    exact ⟨_,w.1,R,he,hy,ht,hx.2,fun t ht => hh t ⟨hx.1.le.trans ht.1,ht.2⟩,hg,hr⟩
  have hpath : ∀ᶠ z in 𝓝 (x,(0:ℝ)), h.D a z.1=0 → 0<z.2 → dips p (dropJ z.1.2 z.2) := by
    rw [←stationary v x] at hgood
    filter_upwards [go_up hD.neg hneg,(glide_reg v).continuous.continuousAt.eventually hgood] with z hz hg h₀ ht
    rw [←he]
    apply hg
    have hu := hz ht
    change -h.D a z.1< -h.D a (glide v z) at hu
    linarith only [hu,h₀]
  obtain ⟨T,hT,hv⟩ := Motion.duration hpath
  have h₀ : h.D a x=0 := by
    change Confinement.delta h.chart.field (a h.u) c=0
    rw [ha];exact sub_eq_zero.mpr hc.fix
  apply h.dips_stop hp hd hT (hv.self_of_nhds T ⟨hT.le,le_rfl⟩ h₀ hT)
  filter_upwards [(hs'.prodMk_nhds h.near).eventually hv,ha''] with n hv he t ht
  apply hv t ⟨ht.1.le,ht.2⟩ _ ht.1
  change Confinement.delta (fit p (h.v n)).field (a (h.v n)) (h.nests n).c=0
  rw [he]
  exact sub_eq_zero.mpr (h.nests n).mid.fix

theorem well (h : WideLast p E) : Well h.chart h.src :=
  ⟨h.range,h.upper,h.zero,(h.box.cap_zero h.range h.left.soft h.zero h.above).2,
    fun _ hp hz => (h.box.split_zero h.range h.left h.zero h.above hz).resolve_left hp.not_gt⟩

theorem no_upper_strong (h : WideLast p E) (hp : LargerSide p) (hd : h.Dual)
    (ht : 0<h.chart.field.trace h.src) : ¬Nonempty (Flight h.chart) := by
  rintro ⟨u⟩
  obtain ⟨φ,hφ,c,hc,hh⟩ := h.mid_tight hp
  have hv := hc.resolve_left (fun hh => ht.ne' hh.2)
  have hf := h.well.past_sign (h.range.finite_fixed (h.box.pure h.range h.left)) h.box.beta.le ht.ne' hv u
  let t := h.subseq φ hφ
  exact no_light (h:=t) hp (fun n => hd (φ n)) ht hv hh hf

theorem strong_obstacle (h : WideLast p E) (hp : LargerSide p) (hd : h.Dual)
    (ht : 0<h.chart.field.trace h.src) : h.cubic :=
  ((h.roof_case hp hd).resolve_left (h.no_upper_strong hp hd ht)).elim
    (fun hv => hv.2) (fun hv => (ht.ne' hv.1).elim)

end Chambers.Ascend.WideLast
