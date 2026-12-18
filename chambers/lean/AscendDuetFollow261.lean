import AscendDuetTouch261

/-! A short comparison at a wall suffices for continuation
    of both strict orbit signs along a trace-sheet curve. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open Bautin.Sky (Flight)
open Shelf (Site)
variable {x : U} {v : Site} {g : ℝ → Site} {s t T : ℝ}

def Maintains (g : ℝ → Site) (t : ℝ) :=
  ∃d,HasDerivAt (fun s=>base (param (g s))) d t ∧ Gain (param (g t)) d

theorem equal_fit {u v : Site} (h : u.1=v.1) : fit (param v) (base (param u))=param u := by
  unfold param Shelf.form fit base
  simp only [h]

theorem reaches_left (h : s<t) (ht : ContinuousAt g t) (k : Flat (param (g t)))
    (hg : ∀u∈Ico s t,Contact x (g u))
    (hp : ∀u∈Ico s t,(g u).1=(g t).1) (hd : Maintains g t) :
    Touch x (g t) ∧ ¬Nonempty (Flight (param (g t)).flipped) := by
  have hh := ht.tendsto.mono_left (show 𝓝[<] t≤𝓝 t from nhdsWithin_le_nhds)
  refine ⟨isClosed_closure.mem_of_tendsto hh ?_,?_⟩
  · filter_upwards [Ioo_mem_nhdsLT h] with u hu
    exact (hg _ (Ioo_subset_Ico_self hu)).1
  rintro ⟨F⟩
  obtain ⟨d,hd,hg'⟩ := hd
  let f := fun u => base (param (g (t+u)))
  have hh : HasDerivAt f d 0 := by
    have hv := (hasDerivAt_id' (0:ℝ)).const_add t
    have hk := hd.scomp_of_eq (0:ℝ) hv (by simp)
    simpa only [Function.comp_def,one_smul] using hk
  obtain ⟨u,hu,hv⟩ := ((show ∀ᶠu in 𝓝[<] (0:ℝ),u∈Ioo (s-t) 0 from Ioo_mem_nhdsLT (sub_neg.mpr h)).and
    (protect k.toLargerSide (Focused.root k.focus) k.room F hh (by simp [f]) hg')).exists
  have hu' : t+u∈Ico s t := ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  unfold f at hv
  rw [equal_fit (hp _ hu')] at hv
  have hz := (hg _ hu').2
  obtain ⟨b,hb⟩ := hz.bed
  exact hb.unfenced hz.carry (hv hb.region)

theorem follow (h : Contact x (g s)) (hc : ∀t∈Icc s T,ContinuousAt g t)
    (ha : ∀t∈Icc s T,(g t).1=(g s).1) (hk : ∀t∈Icc s T,Flat (param (g t)))
    (hh : ∀t∈Ioc s T,Maintains g t ∧ Signal (g t)) :
    ∀t∈Icc s T,Contact x (g t) := by
  apply forever (Q:=fun t=>Contact x (g t)) h
  · intro t ht hv
    filter_upwards [(hc _ ht).eventually hv.persists] with u hu hv
    exact hu (Shelf.grounded (hk _ hv).focus)
  intro t ht hg
  have hv := Ioc_subset_Icc_self ht
  obtain ⟨hd,hf⟩ := reaches_left ht.1 (hc _ hv) (hk _ hv) hg
    (fun u hu => (ha _ ⟨hu.1,hu.2.le.trans ht.2⟩).trans (ha t hv).symm) (hh t ht).1
  exact hd.finish (hk _ hv) hf (hh t ht).2

theorem terminal (hs : s<T) (h : Contact x (g s)) (hc : ∀t∈Icc s T,ContinuousAt g t)
    (ha : ∀t∈Icc s T,(g t).1=(g s).1) (hk : ∀t∈Icc s T,Flat (param (g t)))
    (hh : ∀t∈Ioc s T,Maintains g t) (hP : ∀t∈Ioo s T,Signal (g t)) :
    (∀t∈Ico s T,Contact x (g t)) ∧ Carry (param (g T)) := by
  have hp : ∀t∈Ico s T,Contact x (g t) := by
    intro t ht
    have hf : Icc s t⊆Icc s T := Icc_subset_Icc_right ht.2.le
    exact follow h (fun _ h=>hc _ (hf h)) (fun _ h=>ha _ (hf h)) (fun _ h=>hk _ (hf h))
      (fun y hy=>⟨hh _ ⟨hy.1,hy.2.trans ht.2.le⟩,hP _ ⟨hy.1,hy.2.trans_lt ht.2⟩⟩)
      t ⟨ht.1,le_rfl⟩
  have ht : T∈Icc s T := ⟨hs.le,le_rfl⟩
  obtain ⟨hd,hf⟩ := reaches_left hs (hc _ ht) (hk _ ht) hp
    (fun u hu => (ha _ (Ico_subset_Icc_self hu)).trans (ha T ht).symm) (hh T ⟨hs,le_rfl⟩)
  exact ⟨hp,hd.carry (hk _ ht) hf⟩

end Chambers.Ascend.Duets
