import SecSample261
import WeakRows261
import NodeTable261

/-! A verified weak representative supplies fields on both sides
of the Hopf event in the full real coefficient space. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Double
open Chambers.Affine

def sign (q : Profile) : ℝ := if q.1 = 1 then 1 else -1

def newborn (q : Profile) : Prop :=
  ∃ y : sourceFields (sign q) equalCounts, Hopf.row y = (q,1,1)

def vacant (q : Profile) : Prop := ∃ f ∈ emptySubset, profile f = q

variable {a b c μ : ℝ} {w : Params} {q : Profile}

theorem Clean.clean (h : Clean (a,b,c,μ) q) : Hopf.Clean (secant a b c μ) 0 := by
  obtain ⟨S,P,N,ht,_⟩ := h.table
  change Table (secant a b c μ) _ _ _ at ht
  obtain ⟨C,hC⟩ := h.certify
  obtain ⟨hv,ht',hd⟩ := origin a b c μ
  refine ⟨hv,hd.symm ▸ zero_lt_one,ht',ht.simple,h.inf,C.no_circuit h.inf ht.simple hC,
    fun _ _ hz => C.no_orbit hz,?_⟩
  intro p hp _ he
  by_contra hn
  exact C.trace_ne hn hp he

theorem Clean.both (h : Clean w q) : newborn q ∧ vacant (attracting q) := by
  rcases w with ⟨a,b,c,μ⟩
  let F := shear a b c μ
  have he : Tendsto (fun t => (F t,(0:Plane))) (𝓝 0) (𝓝 (secant a b c μ,0)) := by
    rw [← shear_zero]
    exact ((continuous_shear _ _ _ _).prodMk continuous_const).tendsto 0
  have hd : μ*(1+c) + b*(a-2*c) < 0 := h.focal
  have ha := he.eventually (h.clean.near (Hopf.secant hd.ne))
  have hb := h.near.and ha
  constructor
  · obtain ⟨t,ht,hp,hg⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin).and
      (hb.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨hv,_,ht'⟩ := zero_data a b c μ t
    have ht'' : 0 < tr (F t) 0 := ht'.symm ▸ ht
    obtain ⟨hu,hs⟩ := (hg hv).2 (mul_neg_of_pos_of_neg ht'' hd)
    change sizes (F t) 0 = (1,1) at hs
    have ho : occupied (F t) 0 := occupied_iff.mpr (by rw [hs]; norm_num)
    have hc := CW.of_focus (occupied_focus ho).2 (by simp [Affine.jac,F,shear])
    have hprof : profile (F t) = q := hp.1 ht
    have hσ : sigma (F t) = sign q := congrArg sign hprof
    obtain ⟨y,hy⟩ := Hopf.center_row hu ho ht'' hc hσ (Q:=equalCounts) (by rw [hs]; rfl)
    exact ⟨y,by simpa only [hs,hprof] using hy⟩
  · obtain ⟨t,ht,hp,hg⟩ := ((show ∀ᶠ t in 𝓝[<] (0:ℝ), t<0 from self_mem_nhdsWithin).and
      (hb.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨hv,_,ht'⟩ := zero_data a b c μ t
    have ht'' : tr (F t) 0 < 0 := ht'.symm ▸ ht
    exact ⟨F t,(hg hv).1 (mul_pos_of_neg_of_neg ht'' hd),hp.2 ht⟩

theorem vacant.reverse (h : vacant q) : vacant (Node.swapSign q) := by
  obtain ⟨f,hf,hp⟩ := h
  have he := sizes_scale (by norm_num : (-1:ℝ) ≠ 0) f 0
  rw [neg_one_smul] at he
  have hc : (field f).cycles.encard = (field (-f)).cycles.encard := congrArg Prod.fst he
  refine ⟨-f,⟨(neg_U f).mpr hf.1,?_⟩,by rw [Node.neg_profile,hp]⟩
  apply Set.encard_eq_zero.mp
  rw [← hc,hf.2,encard_empty]

end Chambers.Double
