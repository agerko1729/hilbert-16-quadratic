import SkiesHavenGap261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open FourCycles FourCycles.Saddle
variable {p:Params} {x l n:ℝ}
def shadow (p:Params) (b:ℝ):Params:={p with e:=p.e+b-1,j:=p.j-1-p.A*b}
theorem alpha (ha:0<p.A) (b:ℝ):(shadow p b).α=p.α+1 ∧ (shadow p b).β=p.β-b:=by
  have hn:1+p.A≠0:=(add_pos zero_lt_one ha).ne'
  constructor <;> simp only [Params.α,Params.β,Params.R,Params.xNull_eq,Params.t,shadow] <;>
    field_simp <;>ring
theorem shadow_admit (h:Definite.Small p) (ha:p.α=0) (hb:p.θ<p.β)
    (hr:p.f p.p≤p.θ/p.β) (hq:p.q<1/3) (hs:p.pStar<p.p):
    (shadow p ((p.β-p.θ)/2)).admissible:=by
  let v:=shadow p ((p.β-p.θ)/2)
  obtain ⟨he,hj⟩:=alpha h.A ((p.β-p.θ)/2)
  have he':0<v.α:=by rw [he,ha];norm_num
  have hh:p.θ<v.β:=by rw [hj];linarith only [hb]
  have hd:v.β<p.β:=by rw [hj];linarith only [hb]
  refine ⟨h.A,⟨h.q,hq,h.C.ne,h.θ⟩,he',hh,hs,?_⟩
  exact hr.trans_lt (div_lt_div_of_pos_left h.θ (h.θ.trans hh) hd)
theorem beta_bound (h:Definite.Small p) (ha:p.α=0) (hb:p.θ<p.β)
    (hr:p.f p.p≤p.θ/p.β) (hq:p.q<1/3) (hs:p.pStar<p.p) (hg:Oblique.Paired.gap p):
    (1+p.A)*125*p.k*p.θ/32<p.β:=by
  let v:=shadow p ((p.β-p.θ)/2)
  have hv:v.admissible:=shadow_admit h ha hb hr hq hs
  obtain ⟨l,r,hl,hlp,hpr,hr,hh⟩:=hg
  rw [ha,zero_div,zero_mul,add_zero] at hh
  have hu:= (Oblique.Paired.mean_bounds v hv hl hlp hpr hr).2.2
  change p.k*Oblique.Paired.mean p p.f l r < (1-p.p)*Oblique.Paired.D v at hu
  have hn:1-p.p=1/(1+p.A):=by unfold Params.p;field_simp [(add_pos zero_lt_one h.A).ne'];ring
  have ht:p.k*p.θ<(1-p.p)*Oblique.Paired.D v*p.β:=by
    linarith only [mul_lt_mul_of_pos_right hu (h.θ.trans hb),mul_le_mul_of_nonneg_left hh h.k.le]
  rw [hn,one_div_mul_eq_div,div_mul_eq_mul_div,lt_div_iff₀ (add_pos zero_lt_one h.A)] at ht
  linarith only [ht,mul_lt_mul_of_pos_right (Oblique.Paired.D_limit hv) (h.θ.trans hb)]
end Chambers.Skies.Median.Haven