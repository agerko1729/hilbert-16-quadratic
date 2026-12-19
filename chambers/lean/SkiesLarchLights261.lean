import SkiesLarchTight261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Larch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Chambers.Affine Trine Coast
variable {w:Data} {F:ℝ→Patch} {T:ℝ}
theorem Grove.settled (h:Grove v p) (hk:Reaches v p)
    (hn:¬Nonempty (Bautin.Sky.Flight p)):Sap v p:=by
  obtain ⟨w,hw⟩:=h.proper.install
  have hh:=unharmed hw h.tree hn
  rcases h.angle with ht|ht
  swap
  · obtain ⟨g⟩:=hk.tight (h.tree.cool ht.1 ht.2) hw.go
    obtain ⟨ha,hb⟩:=g.all_down h.rise
    exact ⟨h,ha,hb,hw.eq ▸ hh⟩
  have hf:=expel hw (Dune.Arch.terminal_falls h.tree.toRest ht (h.tree.grade ▸ h.rise.le))
  by_cases he:∃G,(field w.f).PeriodicOrbit G
  · exact h.of_few hw (few hw.h hw.coast.ht hf he) hh
  have hc:=void_clean hw.h hw.weak (fun G hG=>he ⟨G,hG⟩) hh
  obtain ⟨u,hu,he⟩:=first_mul hw.h hw.weak
  obtain ⟨R,hR,h₁⟩:=Hopf.weak_near hc.zero hc.trace hc.positive (he.trans_ne (mul_neg_of_pos_of_neg hu (h.minus hw)).ne)
  have hs:=h₁.and (hc.capture hR)
  rw [←hw.pin_eq] at hs
  obtain ⟨z,hz,hg⟩:=mem_closure_iff_nhds.mp hk _ (h.pin_ct.eventually hs)
  obtain ⟨r,hy⟩:=hg.proper.install
  simp only [mem_setOf_eq] at hz
  rw [hy.pin_eq] at hz
  obtain ⟨u,hu⟩:=hg.cross
  obtain ⟨G,hG,_⟩:=hy.Wake_iff.mpr ⟨_,hu.periodic⟩
  have hk:=hz.2 G hG
  rw [hz.1 hy.h.zn.2.1 hy.weak] at hk;exact hk.elim
theorem lights (_hT:0≤T) (hc:Continuous F) (h₀:Sap v (form (F 0)))
    (h:∀t∈Icc 0 T,Grove v (form (F t)) ∧ Swept F t):∀t∈Icc 0 T,Sap v (form (F t)):=by
  let S:=Icc 0 T
  let K:Set S:={t|¬Sap v (form (F t))}
  have ha:IsClosed K:=by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hg:Sap v (form (F t)):=not_not.mp ht
    have hu:∀ᶠ u in 𝓝 (F t),Grove v (form u)→Sap v (form u):=hg.near
    filter_upwards [(hc.comp continuous_subtype_val).continuousAt.eventually hu] with w hw
    exact not_not.mpr (hw (h _ w.2).1)
  intro t ht
  by_contra hn
  have hK:K.Nonempty:=⟨⟨t,ht⟩,hn⟩
  obtain ⟨u,hu,hmin⟩:=ha.isCompact.exists_isMinOn hK continuous_subtype_val.continuousOn
  let s:ℝ:=u
  have hs:0<s:=u.2.1.lt_of_ne (by intro he;exact hu (he ▸ h₀))

  have hg:∀ᶠt in 𝓝[<] s,Sap v (form (F t)):=by
    filter_upwards [Ioo_mem_nhdsLT hs] with t ht
    have he:t∈S:=⟨ht.1.le,ht.2.le.trans u.2.2⟩
    by_contra ho
    exact ht.2.not_ge (hmin (show (⟨t,he⟩:S)∈K from ho))
  have hb:Grove v (form (F s)):=(h s u.2).1
  have hf:Reaches v (form (F s)):=mem_closure_of_tendsto ((hc.tendsto s).mono_left nhdsWithin_le_nhds) hg
  obtain ⟨d,hd,ht⟩:=(h s u.2).2
  apply hu
  apply hb.settled hf
  exact Bautin.Sky.Press.Larch.avoid (g:=form∘F) (t:=s) ht hb.tree hd (hg.mono fun _ hh=>⟨hh.tree,hh.toGrove.opens,hh.trunk⟩)
end Chambers.Skies.Median.Haven.Larch