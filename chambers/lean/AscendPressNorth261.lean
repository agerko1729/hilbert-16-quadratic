import AscendPressBoth261
import AscendShelfPulse261

/-! Strict angular separation of the two possible
connections on the accessible trace locus. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Press
open FourCycles (Params)
open Ascend (LargerSide Focused FullBox vertex)
variable {p : Params} {a : FourCycles.Positive.Profile}

def north (p : Params) := (1-Real.sqrt (1+4*p.k*p.C))/(2*p.k)
@[simp] theorem north_flip : north p.flipped=north p := rfl
theorem north_eq (u : Flight p) : north p=slope u.b := by
  have h₀ := u.rail_gap (slope u.b)
  have ht := (u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg).2.2.1
  rw [sub_self,zero_mul] at h₀
  have hk : 0<p.k := sub_pos.mpr u.good.upper
  have he : 1+4*p.k*p.C=(1-2*p.k*slope u.b)^2 := by
    unfold railA at h₀
    linear_combination 4*p.k*h₀
  unfold north
  rw [he,Real.sqrt_sq (by linarith only [ht])]
  field_simp;ring

theorem constant_impossible (h : LargerSide p) (w : Focused p) (hb : FullBox p a)
    {m : ℝ} (hc : railA p m=0) (he : railB p m=0) (hz : res p m 0=0) : False := by
  have ht := h.left
  have ha := h.pos
  have hk : 0<p.k := sub_pos.mpr h.right
  have hs := res_low h hb
  have hi : res p (p.q*p.t/p.k) 0-res p m 0=(g p+2*p.q*dip p)*(m-p.q*p.t/p.k) := by unfold res;ring
  have hW : 0<g p+2*p.q*dip p := by unfold dip g;positivity
  have hl : p.q*p.t/p.k<m := sub_pos.mp (pos_of_mul_pos_right (by linarith only [hs,hz,hi]) hW.le)
  have hm := (div_lt_iff₀ hk).mp hl
  have hu : p.j=Ascend.ceiling p p.A p.e := w.ceiling_eq.symm
  have hv : res p m p.A=0 := by rw [res_expand,hc,he,hz];ring
  have hg : res p m p.A=Flight.run p m p.A*(p.q*p.t-p.k*m) := by
    simp only [res,Flight.run,dip,off,g,hu,Ascend.ceiling,Params.k,Params.t]
    field_simp;ring
  have hQ : Flight.run p m p.A=0 := (mul_eq_zero.mp (hg.symm.trans hv)).resolve_right (by linarith)
  have hx : m=p.t/((1+p.q)*p.A)-p.t := by
    have hu : Flight.run p m p.A=p.A^2*(m-(p.t/((1+p.q)*p.A)-p.t)) := by
      simp only [Flight.run,dip,g,off,Params.t];field_simp;ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hu.symm.trans hQ)).resolve_left (pow_ne_zero _ ha.ne'))
  have hC : p.C=p.k*m^2-m := by unfold railA at hc;linarith only [hc]
  have hE : p.e= -(1-p.A)*m-((2*p.q-1)*m+1)*off p := by unfold railB at he;linarith only [he]
  have hd : (Ascend.omega p)^2= -(2*m*p.A+off p)^2 := by
    rw [w.sq,hC,hE,hx]
    simp only [off,Params.k,Params.t]
    field_simp;ring
  linarith only [hd,sq_nonneg (2*m*p.A+off p),sq_pos_of_pos w.pos]

theorem constant_back (h : LargerSide p) (w : Focused p) (hb : FullBox p a)
    (u : Flight p.flipped) : u.firstValue≠slope u.b := by
  intro he
  let m := slope u.b
  have hm (y : ℝ) (hy : 0<y) : u.tangent y=m :=
    le_antisymm (u.tangent_under he.le hy) (u.above_end he.ge hy)
  have he' : u.tangent=ᶠ[𝓝 (1:ℝ)] (fun _ => m) :=
    (show ∀ᶠ y in 𝓝 (1:ℝ), 0<y from Ioi_mem_nhds zero_lt_one).mono hm
  have h₁ := he'.deriv_eq
  rw [(u.tangent_rate zero_lt_one).deriv,deriv_const,div_one] at h₁
  have hA := u.rail_gap m
  rw [show slope u.b=m from rfl,sub_self,zero_mul] at hA
  have h₀ : res p.flipped m 0=0 := by rw [first_sign u,he,sub_self,mul_zero]
  have hB : railB p.flipped m=0 := by
    have hn := u.run_pos zero_lt_one
    unfold Flight.ratioTerm at h₁
    have hz := (div_eq_zero_iff.mp h₁).resolve_right hn.ne'
    rw [hm _ zero_lt_one,res_expand,hA,h₀] at hz
    simpa using hz
  rw [(dual_rail h m).1] at h₀
  rw [(dual_rail h m).2] at hB
  exact constant_impossible h w hb hA (neg_eq_zero.mp ((div_eq_zero_iff.mp hB).resolve_right h.pos.ne'))
    ((div_eq_zero_iff.mp h₀).resolve_right (pow_ne_zero _ h.pos.ne'))

end Chambers.Bautin.Sky.Press