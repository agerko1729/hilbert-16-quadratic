import AscendValeGlobal261
import AscendValeStep261
import TridentTight261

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


variable {a : Patch → Plane} {F : Patch × ℝ → Patch} {J L c : ℝ}
variable {f : Coeff} {b : Bool}

def Core (p : Params) (m : Plane) (J : ℝ) :=
  0<J ∧ (∀ t∈Ioc 0 J,HasRay p.field m t) ∧ δ p m J<0

def Above (p : Params) (m : Plane) (J : ℝ) :=
  ∃ R, J<R ∧ (∀ t∈Icc J R,HasRay p.field m t) ∧ 0<δ p m R

def Outer (p : Params) (a : Patch → Plane) (F : Patch × ℝ→Patch) (c J : ℝ) :=
  ∀ᶠ z : (ℝ × Patch) × ℝ in 𝓝 ((c,code p),0),∀ u : Stack (form z.1.2) (a z.1.2),
    u.c=z.1.1 → u.c<J → J<u.r → model (form z.1.2)∈U → (form z.1.2).field.trace (a z.1.2)<0 →
    0<z.2 → (form (F (z.1.2,z.2))).field.eval (a (F (z.1.2,z.2)))=0 →
    (form (F (z.1.2,z.2))).field.trace (a (F (z.1.2,z.2)))<0 →
    Core (form (F (z.1.2,z.2))) (a (F (z.1.2,z.2))) J →
      Above (form (F (z.1.2,z.2))) (a (F (z.1.2,z.2))) J

theorem Core.breach (h : Core p m J) (he : L∈Ioo 0 J) (hL : 0<δ p m L) (hr : Above p m J) : Breach p m := by
  obtain ⟨R,hR,ht,hs⟩ := hr
  refine ⟨L,J,R,⟨⟨he.2,hR⟩,?_,hL,hs⟩,h.2.2⟩
  intro x hx
  rcases le_total x J with hi|hi
  · exact h.2.1 _ ⟨he.1.trans_le hx.1,hi⟩
  exact ht _ ⟨hi,hx.2⟩

def roadbed (f : Coeff) (b : Bool) (a : Patch→Plane) (J : ℝ) : Set (ℝ × Patch) :=
  {z | z.2∈dock f b ∧ (form z.2).field.trace (a z.2)<0 ∧
    ∃ u : Stack (form z.2) (a z.2),u.c=z.1 ∧ u.c<J ∧ J<u.r}

theorem Harbor.roadbed (u : Harbor f b p) (ha : Pin p (vertex p) a) (hJ : u.c<J)
    (ht : ∀ᶠ n in Peak.tail,J<(u.nests n).r) :
    (u.c,code p)∈closure (roadbed f b a J) := by
  have hc := u.fields.mono_left Peak.tail_le
  rw [u.here] at hc
  apply mem_closure_of_tendsto (u.paths.prodMk_nhds hc)
  filter_upwards [u.paths.eventually (Iio_mem_nhds hJ),ha.match u.toFleet,ht] with n hn he hr
  let v:=u.v n
  let y:=u.nests n
  change code v∈dock f b ∧ v.field.trace (a (code v))<0 ∧ ∃ z : Stack v (a (code v)),z.c=y.c ∧ z.c<J ∧ J<z.r
  rw [show a (code v)=u.a n from he]
  exact ⟨u.docked n,u.sink n,y,rfl,hn,hr⟩

theorem Harbor.space (u : Harbor f b p) (h : Gate f b p) (ho : ¬Fold f b p) (he : ¬Septic p) :
    ∃ R>u.c, ∀ᶠ n in Peak.tail,R<(u.nests n).r := by
  by_contra! hn
  have hr : Tendsto (fun n=>(u.nests n).r) Peak.tail (𝓝 u.c) := by
    apply tendsto_order.mpr
    constructor
    · intro r hr
      filter_upwards [u.paths.eventually (Ioi_mem_nhds hr)] with n h using h.trans (u.nests n).cr
    intro r hr
    obtain ⟨x,hx,hx'⟩ := exists_between hr
    have hh : ∀ᶠ n in Peak.tail,(u.nests n).r≤x := hn x hx
    exact hh.mono fun n h=>h.trans_lt hx'
  exact (u.arrives h hr).elim ho he

theorem Outer.progress (ht : Outer p a F c J) :
    ∀ᶠ z : (ℝ × Patch) × ℝ in 𝓝 ((c,code p),0),z.1∈roadbed f b a J → 0<z.2 →
      (form (F (z.1.2,z.2))).field.eval (a (F (z.1.2,z.2)))=0 →
      (form (F (z.1.2,z.2))).field.trace (a (F (z.1.2,z.2)))<0 →
      Core (form (F (z.1.2,z.2))) (a (F (z.1.2,z.2))) J →
      Above (form (F (z.1.2,z.2))) (a (F (z.1.2,z.2))) J := by
  filter_upwards [ht] with z hz hs
  obtain ⟨hh,htr,u,he,hl,hr⟩ := hs
  exact hz u he hl hr hh.2.1.1 htr

end Chambers.Ascend.Basin.Vale
