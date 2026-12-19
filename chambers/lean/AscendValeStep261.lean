import AscendValeSail261
import AscendValeWall261
import AscendEachTurn261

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

variable {v : ℝ} {b : Bool}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V × ℝ → Patch} {x : V}
theorem signed_c₁ {G : V × ℝ → ℝ} (h : ContDiffAt ℝ 1 G (x,0))
    (hd : signed b (deriv (fun t => G (x,t)) 0)) :
    ∀ᶠ z in 𝓝 (x,(0:ℝ)), 0<z.2 → signed b (G z-G (z.1,0)) := by
  cases b
  · filter_upwards [Duets.OneEach.Glow.less h hd] with z hz ht
    exact sub_neg.mpr (hz ht)
  have hh : deriv (fun t => -G (x,t)) 0<0 := by simpa using neg_neg_of_pos hd
  filter_upwards [Duets.OneEach.Glow.less h.neg hh] with z hz ht
  exact sub_pos.mpr (neg_lt_neg_iff.mp (hz ht))

theorem side_step (h : Area p) (c : Crash p v) (hs : ContDiffAt ℝ 1 f (x,0))
    (ho : f (x,0)=code p) (hd : signed b (deriv (fun t => well (form (f (x,t))) v) 0)) :
    ∀ᶠ z in 𝓝 (x,(0:ℝ)), 0<z.2 → (z.1=x ∨ side (form (f (z.1,0))) b) → side (form (f z)) b := by
  let G := fun z : (V × ℝ) × ℝ => well (form (f (z.1.1,z.2))) z.1.2
  have hG (y : ℝ) : ContDiffAt ℝ 1 G ((x,y),0) := by
    have hi : ContDiffAt ℝ 1 (fun z : (V × ℝ) × ℝ => (z.1.1,z.2)) ((x,y),0) :=
      by fun_prop
    have hw : ContDiffAt ℝ 1 (fun z : (V × ℝ) × ℝ => f (z.1.1,z.2)) ((x,y),0) := hs.comp (f:=fun z : (V × ℝ) × ℝ => (z.1.1,z.2)) ((x,y),0) hi
    have hh : ContDiffAt ℝ 1 (fun z : (V × ℝ) × ℝ => (f (z.1.1,z.2),z.1.2)) ((x,y),0) :=
      hw.prodMk (by fun_prop)
    let q := fun z : (V × ℝ) × ℝ => (f (z.1.1,z.2),z.1.2)
    let w := fun z : Patch × ℝ => well (form z.1) z.2
    have hq : ContDiffAt ℝ 1 q ((x,y),0) := hh
    have hw' : ContDiffAt ℝ 1 w (q ((x,y),0)) := by
      have hv := regular (x:=y) h.toIndex
      change ContDiffAt ℝ 1 w (f (x,0),y);rw [ho];exact hv.contDiffAt
    exact hw'.comp ((x,y),0) hq
  have hh : signed b (deriv (fun t => G ((x,v),t)) 0) := by
    change signed b (deriv (fun t => well (form (f (x,t))) v) 0)
    exact hd
  have H : ∀ᶠ z in 𝓝 (x,(0:ℝ)), ∀ y∈Icc 0 1, 0<z.2 →
      (0<well (form (f (z.1,0))) y ∧ 0<well (form (f z)) y) ∨
        signed b (well (form (f z)) y-well (form (f (z.1,0))) y) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    have hc : ContinuousAt (fun z : (V × ℝ) × ℝ => ((z.1.1,z.2),z.1.2)) ((x,0),y) := by fun_prop
    by_cases h' : y=v
    · subst y
      filter_upwards [hc.eventually (signed_c₁ (hG v) hh)] with z hz ht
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



variable {a : Coeff}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : E × ℝ → Patch} {x : E} {P : Set E}

theorem row (h : Mark p) (ht : x∈closure P) (hw : ∀ y∈P,A (y,0)∈dock a b)
    (ha : ContDiffAt ℝ 1 A (x,0)) (he : A (x,0)=code p)
    (hd : ∀ᶠ s in 𝓝 0,depth (A (x,s))=0)
    (hu : ∀ᶠ z in 𝓝 (x,(0:ℝ)), z.1∈P → 0<z.2 → Win (form (A z)) ∧ side (form (A z)) b) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),Gate a b (form (A (x,s))) := by
  have hi := Index.stays (v:=code p) h.toArea.toIndex
  rw [←he] at hi
  obtain ⟨T,hT,H⟩ := Motion.duration ((ha.eventually (by simp)).and ((ha.continuousAt.eventually hi).and hu))
  filter_upwards [Ioo_mem_nhdsGT hT,hd.filter_mono nhdsWithin_le_nhds] with s hs hd
  have hc := H.self_of_nhds s (Ioo_subset_Icc_self hs)
  apply port hc.2.1 hd
  obtain ⟨u,hv,hl⟩ := mem_closure_iff_seq_limit.mp ht
  have hh := hc.1.continuousAt.tendsto.comp (hl.prodMk_nhds (tendsto_const_nhds (x:=s)))
  apply mem_closure_of_tendsto hh
  filter_upwards [hl.eventually H] with i hi
  apply travel_dock (u:=fun t=>A (u i,t)) (hw _ (hv i)) hs.1.le
  · intro t ht
    exact ((hi t ⟨ht.1,ht.2.trans hs.2.le⟩).1.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  exact fun t ht => (hi t ⟨ht.1.le,ht.2.trans hs.2.le⟩).2.2 (hv i) ht.1


end Chambers.Ascend.Basin.Vale
