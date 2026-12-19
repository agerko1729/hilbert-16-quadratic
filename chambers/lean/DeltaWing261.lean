import DeltaScale261
import DeltaFilm261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Jetty.Triangle
variable {v w:Space} {x y l u s b K:ℝ}
open FourCycles (Params)
open ChamberPressure (Branch)
variable {p:Params} {σ:ℝ}
namespace Film
variable (f:Film p l u)
def track (σ y:ℝ):=coord p σ y (f.pathX (p.A*y))
theorem curve (h:Dock p) (hc:p.C*σ^2=1) (hy:0<y) (hx:p.A*y∈Ioo l u):
    HasDerivAt (f.track σ) (P (scale p σ) y (f.track σ y)/Q (scale p σ) y (f.track σ y)) y:=by
  have ha:=h.apos
  have hs:σ≠0:=by rintro rfl;norm_num at hc
  have hf: f.path.X (p.A*y)≠0:=(f.flow.motion _ hx).moves
  have hd:HasDerivAt (fun y=>p.A*y) p.A y:=by simpa using (hasDerivAt_id' y).const_mul p.A
  apply (((((f.move hx).comp y hd).sub_const (p.A*p.t)).div hd (mul_pos ha hy).ne').const_mul (σ/p.A)).congr_deriv
  simp only [comp_apply,track,f.same hx,Branch.speedD,Params.h,source h hc,speed h hy]
  rw [p.R_expand (mul_pos ha hy).ne']
  unfold coord
  generalize f.path.X (p.A*y)=z at *
  have he:=p.t_mul h.toWall.q2.ne'
  field_simp
  linear_combination p.A*z*he

def wing (h:Dock p) (hc:p.C*σ^2=1) (hl:0<l) (hm:l<p.A) (hu:p.A<u) (hs:p.R u=0)
    (hf:∀ y∈Ioo l u,0<σ*f.path.X y):Wing (scale p σ) (l/p.A) (u/p.A):=by
  have ha:=h.apos
  have h₀:=div_pos hl ha
  have h₁:0<u/p.A:=div_pos (ha.trans hu) ha
  have he (z:ℝ):p.A*(z/p.A)=z:=mul_div_cancel₀ _ ha.ne'
  have hi (z:ℝ) (hz:z∈Ioo (l/p.A) (u/p.A)):p.A*z∈Ioo l u:=by
    rw [mul_comm];exact ⟨(div_lt_iff₀ ha).mp hz.1,(lt_div_iff₀ ha).mp hz.2⟩
  refine ⟨h₀,(div_lt_one ha).mpr hm,(one_lt_div ha).mpr hu,?_,f.track σ,?_,?_,?_,?_,?_⟩
  · rw [null h hc h₁,he,hs,mul_zero]
  · intro z hz
    have hx:p.A*z∈Icc l u:=by rw [mul_comm];exact ⟨(div_le_iff₀ ha).mp hz.1,(le_div_iff₀ ha).mp hz.2⟩
    have ht:ContinuousAt (fun z:ℝ=>p.A*z) z:=continuousAt_const.mul continuousAt_id
    exact (continuousAt_const.mul ((((f.smooth hx).comp ht).sub continuousAt_const).div ht
      (hl.trans_le hx.1).ne')).continuousWithinAt
  · rw [track,he,f.none (by simp),base_coord h h₀]
  · rw [track,he,f.none (by simp),base_coord h h₁]
  · intro z hz
    rw [track,speed h (h₀.trans hz.1),f.same (hi z hz)]
    exact div_pos (hf _ (hi z hz)) (sq_pos_of_pos ha)
  exact fun z hz=>f.curve h hc (h₀.trans hz.1) (hi z hz)
end Film
end Chambers.Jetty.Triangle