import DoubleAlt261
import SectorMark261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Double
open Sector
variable {a b c μ : ℝ} {q : Profile}

theorem Clean.lifted (h : Clean (a,b,c,μ) q) : Hopf.lifted (secant a b c μ) = q := by
  have he : Tendsto (fun t => (shear a b c μ t,(0:Plane))) (𝓝 0) (𝓝 (secant a b c μ,0)) := by
    rw [← shear_zero]
    exact ((continuous_shear _ _ _ _).prodMk continuous_const).tendsto 0
  have h' := h.near.and (he.eventually h.clean.profile)
  obtain ⟨t,ht,hp,hg⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin).and
      (h'.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨hv,_,hr⟩ := zero_data a b c μ t
  exact (hg hv (hr.symm ▸ ht)).symm.trans (hp.1 ht)

theorem Clean.sector (h : Clean (a,b,c,μ) q) :
    ∃ y : Affine.sourceFields (sign q) Affine.equalCounts, Hopf.row y = (q,1,1) ∧
      (detects split y 0 ↔ detects split (secant a b c μ) 0) :=
  marked_split h.clean (Hopf.secant h.focal.ne) h.focal (by simp [Affine.jac,secant]) h.lifted rfl

namespace Witness
theorem cut : detects split (secant 4 0 2 (-5)) 0 := by
  refine ⟨(1,0),?_,point 4 0 (1/3),?_,?_,?_,(2,1),?_,?_,?_⟩ <;>
    norm_num [zeros,vel,hom,secant,point,Prod.ext_iff,Sector.pole,turn,radial,ang,area,Affine.wedge]

private theorem sector13 (v : Plane) (hv : ang (secant 5 40 33 (-11)) v = 0)
    (p : Plane) (hp : p ∈ zeros (secant 5 40 33 (-11))) :
    ∃ c : ℝ, 0 ≤ c ∧ Affine.wedge v p = -c * v.2 := by
  have he : (v.1-2*v.2)*(v.1-4*v.2)*(v.1-5*v.2)=0 := by
    simp [ang,hom,secant] at hv
    linear_combination hv
  have hh : ∃ r : ℝ, 2 ≤ r ∧ r ≤ 5 ∧ v.1=r*v.2 := by
    simp only [mul_eq_zero,sub_eq_zero] at he
    rcases he with (he|he)|he
    · exact ⟨2,le_rfl,by norm_num,he⟩
    · exact ⟨4,by norm_num,by norm_num,he⟩
    · exact ⟨5,by norm_num,le_rfl,he⟩
  obtain ⟨r,h₁,h₂,h₃⟩ := hh
  refine ⟨p.1-r*p.2,?_,by rw [Affine.wedge,h₃]; ring⟩
  rcases solve _ _ _ _ _ hp with rfl|rfl|⟨x,hx,_,rfl⟩
  · simp
  · simp
  have he' : x=33/4 ∨ x= -1 :=
    two_other (a:=5) (b:=40) (c:=33) (μ:=(-11)) (by norm_num) (by norm_num) (by norm_num) hx
  rcases he' with rfl|rfl <;> norm_num [point] <;> linarith

theorem uncut : ¬ detects split (secant 5 40 33 (-11)) 0 := by
  rintro ⟨a,ha,b,hb,_,_,v,he,_,hf⟩
  obtain ⟨c,hc,hc'⟩ := sector13 v he a ha
  obtain ⟨d,hd,hd'⟩ := sector13 v he b hb
  have he' : area (secant 5 40 33 (-11),0,a,b) v = c*d*v.2^2 := by
    simp only [area,sub_zero,hc',hd']; ring
  rw [he'] at hf
  exact hf.not_ge (mul_nonneg (mul_nonneg hc hd) (sq_nonneg _))

end Witness
end Chambers.Double
