import AscendRoofGuide261

/-! Opening a middle root while retaining a strict outward
velocity in the opposite chart. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open FourCycles.Variation (κ)
open Motion
open Joint (pivot)
variable {p : Params} {x : Point} {D : Point → ℝ}

theorem keep_outward {f : Point × ℝ → Base} {d : Base} (h : AnalyticAt ℝ f (x,0))
    (h₀ : f (x,0)=base p) (hp : LargerSide p) (hv : outward p d)
    (hr : HasDerivAt (fun t => f (x,t)) d 0) :
    ∀ᶠ z in 𝓝 (x,(0:ℝ)), ∃ d, HasDerivAt (fun t => f (z.1,t)) d z.2 ∧ outward (fit p (f z)) d := by
  have hc : ContinuousAt (fun z => fderiv ℝ f z (0,1)) (x,0) :=
    ((h.contDiffAt (n:=2)).fderiv_right (m:=1) (by norm_num)).continuousAt.clm_apply continuousAt_const
  have ht := (h.continuousAt.prodMk hc).tendsto
  rw [h₀,(along h).unique hr] at ht
  filter_upwards [h.eventually_analyticAt,ht.eventually (outward_near hp hv)] with z hz hh
  exact ⟨_,along hz,hh⟩

structure Crest (p : Params) (D : Point → ℝ) (x : Point) where
  path : Point × ℝ → Point
  smooth : AnalyticAt ℝ path (x,0)
  begins : ∀ᶠ w in 𝓝 x, path (w,0)=w
  level : ∀ᶠ z in 𝓝 (x,(0:ℝ)), D (path z)=D z.1
  keeps : ∀ᶠ z in 𝓝 (x,(0:ℝ)), 0≤z.2 → 0<col D rad z.1 → 0<col D rad (path z)
  first : ∀ z, (path z).2.1=z.1.2.1+z.2*p.direction.A
  moves : ∀ᶠ z in 𝓝 (x,(0:ℝ)), ∃ d, HasDerivAt (fun t => (path (z.1,t)).2) d z.2 ∧
    outward (fit p (path z).2) d

theorem Crest.origin (g : Crest p D x) : g.path (x,0)=x := g.begins.self_of_nhds

theorem crest (hx : x.2=base p) (h : AnalyticAt ℝ D x) (hp : LargerSide p)
    (hA : 0<p.direction.A) (hk : κ p≤0) (hq : 1/2≤p.q) (hd : 0≤col D rad x)
    (hf : col D rad x=0 → 0<col D bias x ∧ col D (pivot p 0) x<0 ∧
      (Q D x rad rad=0 → 0<Q D x rad (pivot p 0)*col D bias x-col D (pivot p 0) x*Q D x rad bias)) :
    Nonempty (Crest p D x) := by
  rcases hd.eq_or_lt with ht|ht
  · have ht := ht.symm
    obtain ⟨hb,hv,hw⟩ := hf ht
    let v := fun s : ℝ => pivot p 0-s • shear
    have hv₀ : v 0=pivot p 0 := by simp [v]
    have hc : Continuous (fun s => col D (v s) x) := by unfold col v;fun_prop
    have h₁ : ∀ᶠ s in 𝓝 (0:ℝ), col D (v s) x<0 := hc.continuousAt.eventually_mem (Iio_mem_nhds (hv₀.symm ▸ hv))
    have h₂ : ∀ᶠ s in 𝓝 (0:ℝ), Q D x rad rad=0 → 0<Q D x rad (v s)*col D bias x-col D (v s) x*Q D x rad bias := by
      by_cases hh : Q D x rad rad=0
      · have hc : Continuous (fun s => Q D x rad (v s)*col D bias x-col D (v s) x*Q D x rad bias) := by
          unfold Q col v;fun_prop
        have he := hw hh
        rw [←hv₀] at he
        exact (hc.continuousAt.eventually_mem (Ioi_mem_nhds he)).mono fun _ hg _ => hg
      exact Eventually.of_forall (fun _ h => (hh h).elim)
    obtain ⟨s,hs,hv,hQ⟩ := (eventually_mem_nhdsWithin.and
      ((h₁.and h₂).filter_mono (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))).exists
    obtain ⟨c,g,hg⟩ := increase h ht hb hQ
    refine ⟨⟨g.path,g.smooth,g.begins,g.level,?_,?_,?_⟩⟩
    · filter_upwards [g.improves h hg] with z hz ht hs
      exact hs.trans_le (hz ht)
    · intro z; simp [Fix.path,travel,v,pivot,Joint.pure,bias,rad,shear]
    have he : col D (v s+c • rad) x=col D (v s) x := by
      unfold col at ht ⊢
      rw [map_add,map_smul,ht,smul_zero,add_zero]
    have hv' := pivot_outward (c:=c) hp hA hk hq hs (neg_pos.mpr (div_neg_of_neg_of_pos (he.trans_lt hv) hb))
    simp only [neg_smul,←sub_eq_add_neg] at hv'
    have ho : (g.path (x,0)).2=base p := by rw [g.origin,hx]
    exact keep_outward (analyticAt_snd.comp g.smooth) ho hp hv' (g.velocity h hb.ne').snd
  let y := pivot p 0-(1:ℝ) • shear+(0:ℝ) • rad+(1:ℝ) • bias
  obtain ⟨g⟩ := fix h y rad ht.ne'
  refine ⟨⟨g.path,g.smooth,g.begins,g.level,?_,?_,?_⟩⟩
  · have hv := (col_reg h rad).continuousAt.eventually_mem (Ioi_mem_nhds ht)
    rw [←g.origin] at hv
    filter_upwards [g.smooth.continuousAt.eventually hv] with z hz _ _
    exact hz
  · intro z; simp [Fix.path,travel,y,pivot,Joint.pure,bias,rad,shear]
  have hv : outward p y.2 := pivot_outward hp hA hk hq zero_lt_one zero_lt_one
  have ho : (g.path (x,0)).2=base p := by rw [g.origin,hx]
  apply keep_outward (analyticAt_snd.comp g.smooth) ho hp hv
  have hx : HasDerivAt (fun t => (g.path (x,t)).2) (y - (col D y x / col D rad x) • rad).2 0 :=
    (g.velocity h ht.ne').snd
  apply hx.congr_deriv
  simp [rad]

end Chambers.Ascend