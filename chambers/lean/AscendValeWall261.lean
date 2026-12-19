import AscendValeDock261
import AscendBasinAway261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open scoped ContDiff
variable {x v : ℝ} {b : Bool}
theorem regular (h : Index p) : AnalyticAt ℝ (fun z : Patch × ℝ => well (form z.1) z.2) (code p,x) := by
  have hv : 1+2*(code p,x).1.1.1≠0 := h.bank.ne'
  apply ContDiffAt.analyticAt
  simp only [well,form,FourCycles.Confinement.c₁,FourCycles.Confinement.c₂,Params.t]
  fun_prop
theorem side_cont (h : Index p) (hs : side p b) : ∀ᶠ z in 𝓝 (code p),side (form z) b := by
  cases b
  · obtain ⟨v,hv,hh⟩ := hs
    have ht := (regular (x:=v) h).continuousAt.eventually_mem (Iio_mem_nhds hh)
    filter_upwards [(continuousAt_id.prodMk (continuousAt_const (y:=v))).eventually ht] with z hz
    exact ⟨v,hv,hz⟩
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  exact fun y hy => (regular (x:=y) h).continuousAt.eventually_mem (Ioi_mem_nhds (hs y hy))
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V × ℝ → Patch} {x : V} {d : Base}
theorem forward_side (h : Area p) (c : Crash p v) (hs : AnalyticAt ℝ f (x,0))
    (ho : f (x,0)=code p) (hd : HasDerivAt (fun t => well (form (f (x,t))) v) (speed p v d) 0)
    (he : signed b (Basin.speed p v d)) :
    ∀ᶠ z in 𝓝 (x,(0:ℝ)), 0<z.2 → (z.1=x ∨ side (form (f (z.1,0))) b) → side (form (f z)) b := by
  let G := fun z : (V × ℝ) × ℝ => well (form (f (z.1.1,z.2))) z.1.2
  have hG (y : ℝ) : AnalyticAt ℝ G ((x,y),0) := by
    have hi : AnalyticAt ℝ (fun z : (V × ℝ) × ℝ => (z.1.1,z.2)) ((x,y),0) :=
      (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
    have hw : AnalyticAt ℝ (fun z : (V × ℝ) × ℝ => f (z.1.1,z.2)) ((x,y),0) := hs.comp_of_eq hi rfl
    have hh : AnalyticAt ℝ (fun z : (V × ℝ) × ℝ => (f (z.1.1,z.2),z.1.2)) ((x,y),0) :=
      hw.prod (analyticAt_snd.comp analyticAt_fst)
    let q := fun z : (V × ℝ) × ℝ => (f (z.1.1,z.2),z.1.2)
    let w := fun z : Patch × ℝ => well (form z.1) z.2
    have hq : AnalyticAt ℝ q ((x,y),0) := hh
    have hw' : AnalyticAt ℝ w (q ((x,y),0)) := by
      have hv := regular (x:=y) h.toIndex
      change AnalyticAt ℝ w (f (x,0),y);rw [ho];exact hv
    exact hw'.comp hq
  have hh : signed b (deriv (fun t => G ((x,v),t)) 0) := by
    change signed b (deriv (fun t => well (form (f (x,t))) v) 0)
    rw [hd.deriv]
    exact he
  have H : ∀ᶠ z in 𝓝 (x,(0:ℝ)), ∀ y∈Icc 0 1, 0<z.2 →
      (0<well (form (f (z.1,0))) y ∧ 0<well (form (f z)) y) ∨
        signed b (well (form (f z)) y-well (form (f (z.1,0))) y) := by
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
  rcases hh with hx|hh
  · cases b
    · have hc : well (form (f (z.1,0))) v=0 := by rw [hx,ho,form_code,c.vanish]
      have hv := hz v ⟨c.low.le,c.high.le⟩ ht
      refine ⟨v,⟨c.low.le,c.high.le⟩,?_⟩
      rw [hc] at hv
      simpa [signed] using hv
    intro y hy
    rcases hz y hy ht with hu|hu
    · exact hu.2
    rw [hx,ho,form_code] at hu
    have hi : 0≤well p y := by
      by_cases e : y=v
      · rw [e,c.vanish]
      exact (c.only h hy e).le
    exact hi.trans_lt (sub_pos.mp hu)
  cases b
  · obtain ⟨y,hy,hi⟩ := hh
    rcases hz y hy ht with hu|hu
    · exact (hi.not_ge hu.1.le).elim
    exact ⟨y,hy,(sub_neg.mp hu).trans hi⟩
  intro y hy
  rcases hz y hy ht with hu|hu
  · exact hu.2
  exact (hh y hy).trans (sub_pos.mp hu)


end Chambers.Ascend.Basin.Vale
