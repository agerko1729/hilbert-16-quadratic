import VaultCloud261
import OvalMotion261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Vault
open Chambers.Fence.Fact (Shape)
variable {u v w : Shape}
def along (u : Shape) (b : ℝ) := u.F (u.start-b)
def Reach (u v : Shape) := ∀ᶠ b in 𝓝[>] (0:ℝ), JoinedIn U (along u b) (along v b)
theorem Reach.trans (h : Reach u v) (k : Reach v w) : Reach u w :=
  (h.and k).mono (fun _ hb => hb.1.trans hb.2)
theorem Reach.symm (h : Reach u v) : Reach v u := h.mono (fun _ hb => hb.symm)
variable {X : Type*} [TopologicalSpace X] {x : X} {a : X → Shape} {b : X → ℝ}
theorem Warm.enter (h : Warm (a x)) (hm : Shape.Motion a x) (hb : ContinuousAt b x) (he : b x=0) :
    ∀ᶠ y in 𝓝 x, Warm (a y) → 0<b y → along (a y) (b y)∈U := by
  have hc : ContinuousAt (fun y => (a y).start-b y) x := hm.rates.1.sub hb
  have ht : Tendsto (fun y => along (a y) (b y)) (𝓝 x) (𝓝 ((a x).F (a x).start)) := by
    have hh := (hm.field hc).tendsto
    simpa only [along,he,sub_zero] using hh
  have hv := (hc.pow 2).eventually_lt hm.rates.2.2 (show ((a x).start-b x)^2<(a x).width by rw [he,sub_zero];exact h.valid)
  have hp := ht.eventually (h.toShelter.fair (h.toShelter.positive h.heat).ne')
  filter_upwards [hv,hp] with y hv hp h' hq
  have hi := sub_lt_self (a y).start hq
  exact hp ((h'.toBase.ends hv).strong ((a y).north hi).ne (h'.toShelter.south hi.le).ne')

theorem tube (P : ℝ → Shape) (h₀ : P 0=u) (h₁ : P 1=v)
    (hw : ∀ t∈Icc (0:ℝ) 1, Warm (P t)) (hc : ∀ t∈Icc (0:ℝ) 1, Shape.Motion P t) : Reach u v := by
  let F := fun d t => along (P t) d
  have hg : ∀ᶠ d in 𝓝 (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, t ∈ Icc (0:ℝ) 1 → 0<d → F d t ∈ U := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    obtain ⟨hq,hD,hs,hp⟩ := hc t ht
    have h : Shape.Motion (fun z : Plane => P z.2) (0,t) :=
      ⟨hq.comp_of_eq continuousAt_snd rfl,hD.comp_of_eq continuousAt_snd rfl,
        hs.comp_of_eq continuousAt_snd rfl,hp.comp_of_eq continuousAt_snd rfl⟩
    have he := Warm.enter (x:=((0,t):Plane)) (a:=fun z : Plane => P z.2) (hw t ht) h continuousAt_fst rfl
    filter_upwards [he] with z hz ht hd
    exact hz (hw _ ht) hd
  filter_upwards [hg.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with d hd hs
  have hh : ContinuousOn (F d) (Icc 0 1) := by
    intro t ht
    have hm := hc t ht
    exact (hm.field (hm.rates.1.sub continuousAt_const)).continuousWithinAt
  apply JoinedIn.ofLine hh (by simp [F,h₀]) (by simp [F,h₁])
  rintro _ ⟨t,ht,rfl⟩
  exact hd t ht ht hs

theorem motion {q c r d : X → ℝ} (hq : ContinuousAt q x) (ha : ContinuousAt c x)
    (hr : ContinuousAt r x) (hd : ContinuousAt d x) (he : q x≠0) :
    Shape.Motion (fun y => shape (q y) (c y) (r y) (d y)) x := by
  refine ⟨hq,hd,?_,?_⟩ <;> unfold shape length L <;> dsimp only <;> fun_prop
end Chambers.Fence.Vault