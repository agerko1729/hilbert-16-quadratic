import AscendRailTop261

/-! At a saturated strong maximum any hypothetical
front obstruction is separated from the opposite wall.
Strict descent in the constant term now suffices. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.WideLast
open FourCycles One.Stable Motion
open Confinement (HasRay)
open Bautin.Sky (Flight)
variable {p : Params} {E : ℝ} {c : ℝ}

section
variable (h : WideLast p E) (hp : LargerSide p)
include h hp

theorem drop_follow {T : ℝ} (ht : 0<T) (n : ℕ)
    (hf : ∀ t∈Ioc 0 T, dips p (dropJ (h.v n) t) ∧ ¬Nonempty (Flight (fit p (dropJ (h.v n) t)).flipped)) : dropJ (h.v n) T∈wideEligible p E := by
  let g := dropJ (h.v n)
  have hg : Continuous g := drop_cont.comp (continuous_const.prodMk continuous_id)
  let S := Icc 0 T ∩ g ⁻¹' wideEligible p E
  have hb : closure S⊆Icc 0 T := closure_minimal inter_subset_left isClosed_Icc
  have hc := isCompact_Icc.of_isClosed_subset isClosed_closure hb
  have hs : 0∈S := ⟨⟨le_rfl,ht.le⟩,by simpa [g] using h.members n⟩
  obtain ⟨b,hb',hm⟩ := hc.exists_isMaxOn ⟨_,subset_closure hs⟩ continuous_id.continuousOn
  obtain ⟨h₀,h₁⟩ := hb hb'
  have hclos : g b∈closure (wideEligible p E) :=
    closure_minimal (show S⊆g ⁻¹' closure (wideEligible p E) from fun _ h => subset_closure h.2) (isClosed_closure.preimage hg) hb'
  have hs' : g b∈wideEligible p E := by
    rcases h₀.eq_or_lt with rfl|h₀
    · exact hs.2
    obtain ⟨⟨m,L,R,hw⟩,hb⟩ := hf b ⟨h₀,h₁⟩
    have hf := (h.nests n).recede (h.mirror n hp) (h.beta n) (drop_guard (h.mirror n hp) h₀).1
    exact pocket_closed hp (h.members n).1 (h.members n).2.1 hf hb hw hclos
  rcases h₁.eq_or_lt with e|hl
  · exact e ▸ hs'
  have hu : ∀ᶠ t in 𝓝 b, g t∈wideEligible p E := by
    filter_upwards [hg.continuousAt.eventually (wide_open hp hs')] with t ht
    exact ht (h.members n).1 (h.members n).2.1
  obtain ⟨t,ht,hs⟩ := ((show ∀ᶠ t in 𝓝[>] b, t∈Ioo b T from Ioo_mem_nhdsGT hl).and
    (hu.filter_mono nhdsWithin_le_nhds)).exists
  exact (ht.1.not_ge (hm (subset_closure ⟨⟨h₀.trans ht.1.le,ht.2.le⟩,hs⟩))).elim

theorem drop_stop {T : ℝ} (ht : 0<T) (hu : dips p (dropJ h.u T) ∧ ¬Nonempty (Flight (fit p (dropJ h.u T)).flipped))
    (hf : ∀ᶠ n in (tail:Filter ℕ), ∀ t∈Ioc 0 T, dips p (dropJ (h.v n) t) ∧ ¬Nonempty (Flight (fit p (dropJ (h.v n) t)).flipped)) : False := by
  have hc := (drop_cont.tendsto (h.u,T)).comp (h.near.prodMk_nhds tendsto_const_nhds)
  have hv : dropJ h.u T∈closure (wideEligible p E) :=
    mem_closure_of_tendsto hc (hf.mono fun n hn => h.drop_follow hp ht n hn)
  have hf := h.front hp (drop_guard h.range ht).1
  obtain ⟨⟨m,L,R,hw⟩,hb⟩ := hu
  have hh := pocket_closed hp (u:=dropJ h.u T) h.initial h.barrier hf hb hw hv
  have hn := h.strict hp hh
  exact lt_irrefl h.u.1 hn

end
variable {h : WideLast p E}

theorem dark (hp : LargerSide p) (hrc : Flight h.chart) (ht : 0<h.chart.field.trace h.src)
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
  have hpath : ∀ᶠ z in 𝓝 (x,(0:ℝ)), h.D a z.1=0 → 0<z.2 → dips p (dropJ z.1.2 z.2) ∧
      ¬Nonempty (Flight (fit p (dropJ z.1.2 z.2)).flipped) := by
    have hm : ∀ᶠ z in 𝓝 x, ¬Nonempty (Flight (fit p z.2).flipped) := (continuousAt_snd (p:=x)).eventually (h.no_mirror hp hrc)
    rw [←stationary v x] at hm
    rw [←stationary v x] at hgood
    filter_upwards [go_up hD.neg hneg,(glide_reg v).continuous.continuousAt.eventually (hgood.and hm)] with z hz hgm h₀ ht
    obtain ⟨hg,hm⟩ := hgm
    rw [←he]
    refine ⟨?_,hm⟩
    apply hg
    have hu := hz ht
    change -h.D a z.1< -h.D a (glide v z) at hu
    linarith only [hu,h₀]
  obtain ⟨T,hT,hv⟩ := Motion.duration hpath
  have h₀ : h.D a x=0 := by
    change Confinement.delta h.chart.field (a h.u) c=0
    rw [ha];exact sub_eq_zero.mpr hc.fix
  apply h.drop_stop hp hT (hv.self_of_nhds T ⟨hT.le,le_rfl⟩ h₀ hT)
  filter_upwards [(hs'.prodMk_nhds h.near).eventually hv,ha''] with n hv he t ht
  apply hv t ⟨ht.1.le,ht.2⟩ _ ht.1
  change Confinement.delta (fit p (h.v n)).field (a (h.v n)) (h.nests n).c=0
  rw [he]
  exact sub_eq_zero.mpr (h.nests n).mid.fix

theorem strong_front (h : WideLast p E) (hp : LargerSide p) 
    (ht : 0<h.chart.field.trace h.src) : ¬Nonempty (Flight h.chart) := by
  rintro ⟨u⟩
  obtain ⟨φ,hφ,c,hc,hh⟩ := h.mid_tight hp
  have hv := hc.resolve_left (fun hh => ht.ne' hh.2)
  have hf := h.well.past_sign (h.range.finite_fixed (h.box.pure h.range h.left)) h.box.beta.le ht.ne' hv u
  let t := h.subseq φ hφ
  exact dark (h:=t) hp u ht hv hh hf

end Chambers.Ascend.WideLast