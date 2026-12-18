import AscendBasinCone261

/-! Uniform one-sided motion away from a passive
collision. The stationary ordinate need not be chosen
along the moving paths. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles (Params)
variable {p : Params} {v : ℝ} {b : Bool}

theorem well_reg (p : Params) : ContDiff ℝ ω (fun z : Base × ℝ => well (fit p z.1) z.2) := by
  simp only [well,fit,FourCycles.Confinement.c₁,FourCycles.Confinement.c₂,Params.t]
  fun_prop

theorem well_D (p : Params) (v : ℝ) {a : ℝ → Base} {s : ℝ} {d : Base}
    (hd : HasDerivAt a d s) (h₀ : a s=base p) :
    HasDerivAt (fun t => well (fit p (a t)) v) (speed p v d) s := by
  have A : HasDerivAt (fun t => (a t).1) d.1 s := hd.fst
  have e : HasDerivAt (fun t => (a t).2.1) d.2.1 s := hd.snd.fst
  have j : HasDerivAt (fun t => (a t).2.2) d.2.2 s := hd.snd.snd
  have hh := (((e.mul_const (v^3)).const_sub (p.C*v^4)).fun_add
    ((j.fun_sub (A.mul_const p.t)).mul_const (v^2)))
  apply ((hh.fun_sub ((((A.sub_const 1).fun_mul A).mul_const p.t).mul_const v)).fun_add
    (((A.fun_pow 2).const_mul p.q).mul_const (p.t^2))).congr_deriv
  simp [speed,h₀,base];ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V × ℝ → Base} {x : V} {d : Base}

theorem signed_step {G : V × ℝ → ℝ} (h : AnalyticAt ℝ G (x,0))
    (hd : signed b (deriv (fun t => G (x,t)) 0)) :
    ∀ᶠ z in 𝓝 (x,(0:ℝ)), 0<z.2 → signed b (G z-G (z.1,0)) := by
  cases b
  · change deriv _ _<0 at hd
    have hh : 0<deriv (fun t => (-G) (x,t)) 0 := by simpa using neg_pos.mpr hd
    filter_upwards [strict_step h.neg hh] with z hz ht
    exact sub_neg.mpr (neg_lt_neg_iff.mp (hz ht))
  filter_upwards [strict_step h hd] with z hz ht
  exact sub_pos.mpr (hz ht)

theorem Area.keep_side (h : Area p) (c : Crash p v) (hs : AnalyticAt ℝ f (x,0))
    (ho : f (x,0)=base p) (hd : HasDerivAt (fun t => f (x,t)) d 0)
    (he : signed b (Basin.speed p v d)) :
    ∀ᶠ z in 𝓝 (x,(0:ℝ)), 0≤z.2 → side (fit p (f (z.1,0))) b → side (fit p (f z)) b := by
  let G := fun z : (V × ℝ) × ℝ => well (fit p (f (z.1.1,z.2))) z.1.2
  have hG (y : ℝ) : AnalyticAt ℝ G ((x,y),0) := by
    have hi : AnalyticAt ℝ (fun z : (V × ℝ) × ℝ => (z.1.1,z.2)) ((x,y),0) :=
      (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
    have hw : AnalyticAt ℝ (fun z : (V × ℝ) × ℝ => f (z.1.1,z.2)) ((x,y),0) := hs.comp_of_eq hi rfl
    have hh : AnalyticAt ℝ (fun z : (V × ℝ) × ℝ => (f (z.1.1,z.2),z.1.2)) ((x,y),0) :=
      hw.prod (analyticAt_snd.comp analyticAt_fst)
    let q := fun z : (V × ℝ) × ℝ => (f (z.1.1,z.2),z.1.2)
    let w := fun z : Base × ℝ => well (fit p z.1) z.2
    have hq : AnalyticAt ℝ q ((x,y),0) := hh
    have hw' : AnalyticAt ℝ w (q ((x,y),0)) := (well_reg p).contDiffAt.analyticAt
    exact hw'.comp hq
  have hh : signed b (deriv (fun t => G ((x,v),t)) 0) := by
    change signed b (deriv (fun t => well (fit p (f (x,t))) v) 0)
    rw [(well_D p v hd ho).deriv]
    exact he
  have H : ∀ᶠ z in 𝓝 (x,(0:ℝ)), ∀ y∈Icc 0 1, 0<z.2 →
      (0<well (fit p (f (z.1,0))) y ∧ 0<well (fit p (f z)) y) ∨
        signed b (well (fit p (f z)) y-well (fit p (f (z.1,0))) y) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    have hc : ContinuousAt (fun z : (V × ℝ) × ℝ => ((z.1.1,z.2),z.1.2)) ((x,0),y) := by fun_prop
    by_cases h' : y=v
    · subst y
      filter_upwards [hc.eventually (signed_step (hG v) hh)] with z hz ht
      exact .inr (hz ht)
    have h₀ : 0<G ((x,y),0) := by simpa [G,ho] using c.only h hy h'
    have he' := (hG y).continuousAt.eventually_mem (Ioi_mem_nhds h₀)
    have ho' : ContinuousAt (fun z : (V × ℝ) × ℝ => ((z.1.1,z.2),(0:ℝ))) ((x,0),y) := by fun_prop
    filter_upwards [ho'.eventually he',hc.eventually he'] with z h₁ h₂ _
    exact .inl ⟨h₁,h₂⟩
  filter_upwards [H] with z hz ht hh
  rcases ht.eq_or_lt with h'|ht
  · rw [h'] at hh;exact hh
  cases b
  · obtain ⟨y,hy,hi⟩ := hh
    rcases hz y hy ht with hu|hu
    · exact (hi.not_ge hu.1.le).elim
    exact ⟨y,hy,(sub_neg.mp hu).trans hi⟩
  intro y hy
  rcases hz y hy ht with hu|hu
  · exact hu.2
  exact (hh y hy).trans (sub_pos.mp hu)

end Chambers.Ascend.Basin