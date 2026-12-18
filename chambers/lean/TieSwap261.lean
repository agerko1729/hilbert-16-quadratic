import TieFrame261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Tie.Sym
open Chambers.Affine Chambers.Signs
variable (p : Sym)

def vary (z : ℝ) := { p with t := p.t+z }

theorem either (ht : p.t < -1) (he : p.E < 0) (hf : p.make ∈ U) :
    ¬wide p.make 0 := by
  intro hw
  have hc : Continuous (fun z : ℝ => (p.vary z).make) := by
    unfold vary make; fun_prop
  have hz : p.vary 0 = p := by simp [vary]
  have hm : Tendsto (fun z : ℝ => ((p.vary z).make,(0:Plane))) (𝓝[>] 0) (𝓝 (p.make,0)) := by
    have hd := (hc.prodMk (continuous_const (y:=(0:Plane)))).tendsto 0
    rw [hz] at hd
    exact hd.mono_left nhdsWithin_le_nhds
  have hh := hm.eventually (Capture.mark_constant hf (occupied_focus hw.occ).1)
  have hd : ∀ᶠ z in 𝓝[>] (0:ℝ), (p.vary z).t < -1 ∧ (p.vary z).E < 0 := by
    have h₁ : Continuous (fun z : ℝ => (p.vary z).t) := by unfold vary; fun_prop
    have h₂ : Continuous (fun z : ℝ => (p.vary z).E) := by unfold E vary; fun_prop
    exact ((h₁.continuousAt.eventually_lt_const (by simpa [hz] using ht)).and
      (h₂.continuousAt.eventually_lt_const (by simpa [hz] using he))).filter_mono nhdsWithin_le_nhds
  have hg := ((continuous_fst.tendsto _).comp hm).eventually (open_U.mem_nhds hf)
  obtain ⟨z,⟨h₁,h₂⟩,h₃,h₄,h₅⟩ := (hd.and ((Line.generic (p.t+2)).and (hg.and hh))).exists
  have h₆ : (p.vary z).t+2 ≠ 0 := by simpa [vary,add_right_comm] using h₃
  apply (p.vary z).thin h₁ h₆ h₂ h₄
  have hx := h₅ (by simp [vel,hom,make])
  unfold wide
  rwa [hx]

def swap : Sym := ⟨p.t,p.d,p.c,p.b,p.a⟩
def flip : Matrix2 := ((0,1),(1,0))

theorem transfer : Pushes flip 0 p.make p.swap.make := by
  constructor
  · norm_num [flip,determinant,wedge]
  intro z
  simp only [ext_apply,pairH,smul_zero,add_zero]
  ext <;> simp [make,flip,act,hom,swap] <;> ring

theorem bound (ht : p.t < -1) (hf : p.make ∈ U)
    (hw : 0 < weight p.make 0 (1,0) * weight p.make 0 (0,1)) : ¬wide p.make 0 := by
  have hz : weight p.make 0 (1,0) * weight p.make 0 (0,1) = -(p.t-1)^2*(p.E*p.swap.E) := by
    simp [weight,aux,mate,act,adj,jac,wedge,turn,hom,make,swap,E]
    ring
  rw [hz] at hw
  have hh := neg_of_mul_pos_right hw (neg_nonpos.mpr (sq_nonneg _))
  rcases mul_neg_iff.mp hh with h | h
  · intro he
    apply p.swap.either ht h.2 (p.transfer.regular.mpr hf)
    unfold wide at he ⊢
    rwa [p.transfer.sizes_eq,act_zero,zero_add] at he
  exact p.either ht h.1 hf

end Chambers.Tie.Sym
