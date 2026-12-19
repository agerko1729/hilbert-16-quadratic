import HingeCove261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {a b:Coeff}
theorem walk {X:Type*} [TopologicalSpace X] {S:Set X} (h:IsPreconnected S) {D:X→Prop}
    (hd:∀x∈S,∀ᶠy in 𝓝[S] x,D y ↔ D x) {x y:X} (hx:x∈S) (hy:y∈S) (he:D x):D y:=by
  let A:=interior {x|x∈S → D x}
  let B:=interior {x|x∈S → ¬D x}
  have hm (u) (hu:u∈S):(D u→u∈A) ∧ (¬D u→u∈B):=by
    have hh:=eventually_nhdsWithin_iff.mp (hd u hu)
    exact ⟨fun ha=>mem_interior_iff_mem_nhds.mpr (hh.mono fun _ h hy=>(h hy).mpr ha),
      fun hb=>mem_interior_iff_mem_nhds.mpr (hh.mono fun _ h hy=>mt (h hy).mp hb)⟩
  by_contra! hn
  obtain ⟨z,hz,ha,hb⟩:=h A B isOpen_interior isOpen_interior
    (fun u hu=>(em (D u)).imp (hm u hu).1 (hm u hu).2)
    ⟨x,hx,(hm x hx).1 he⟩ ⟨y,hy,(hm y hy).2 hn⟩
  exact interior_subset hb hz (interior_subset ha hz)
theorem Patch.local_cove (hf:Patch f) (a:Coeff):∀ᶠ g in 𝓝 f,Cove g a ↔ Cove f a:=by
  obtain ⟨b,hb⟩:=hf.cove
  filter_upwards [hb.near,hf.near] with g hg hp
  exact ⟨fun h=>hb.pass (hg.join h hp),fun h=>hg.pass (hb.join h hf)⟩
theorem across {S:Set Coeff} (h:IsPreconnected S) (hp:∀f∈S,Patch f)
    (hf:f∈S) (hg:g∈S) (he:Cove f a):Cove g a:=
  walk h (fun f hf=>((hp f hf).local_cove a).filter_mono nhdsWithin_le_nhds) hf hg he
theorem bypass {S:Set Coeff} (h:IsPreconnected S) (hp:∀f∈S,Patch f)
    (hf:f∈S) (hg:g∈S) (he:f∈U) (hu:g∈U):JoinedIn U f g:=
  (across h hp hg hf (Cove.live hu)).me he
def Passage:Prop:=∀f,Patch f→f∈U→Rock.Spring.Access f
theorem works (ht:Passage):Last.tally 2 1 3≤3:=by
  apply Rock.Spring.upper
  intro p M N r m hf hr hz hd
  have hs:Safe p.make m:=⟨hf.degree,hd.2,aligned_of (direct_of hd),beginHot hf hd hr hz⟩
  exact ht _ ⟨_,hd.1.zero,hs,enough hd.1.live hd.1.zero (congrArg Prod.snd hd.1.full).ge⟩ hd.1.live

end Chambers.Hinge
