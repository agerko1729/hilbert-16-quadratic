import InletBorder261

/-! Opening the passive pair and retaining the lower bound
    for C on the linearized variation in coefficient space. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a:Sheet} {A:ℝ}
def Vary (a:Sheet):Vector:=⟨a.db,a.dc,a.de⟩
abbrev Steps:=Sheet×ℝ
theorem Plateau.sample_near (h:a.Plateau) (hl:0<a.Λ):
    ∀ᶠ z:Steps in 𝓝 (a,0),0<z.2 → ∃x<0,
      Rectangle.residual z.1.q (z.1.B+z.2*a.db) (z.1.C+z.2*a.dc) (z.1.Δ+z.2*a.de) x<0:=by
  let F:=fun z:Steps=>Rectangle.residual z.1.q (z.1.B+z.2*a.db) (z.1.C+z.2*a.dc) (z.1.Δ+z.2*a.de)
  rcases h.2.1.eq_or_lt with he|he
  · have hk:a.Vary.track a.u<0:=by
      have hm:=opens he
      have he: -a.u^2*a.Λ<0:=mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero h.un.ne)) hl
      exact neg_of_mul_neg_right (hm.trans_lt he) (by linarith only [h.un])
    have hc:Continuous (fun z:Steps=>a.Vary.track z.1.u):=by unfold Vector.track;fun_prop
    filter_upwards [((cu.comp continuous_fst).tendsto (a,(0:ℝ))).eventually_lt_const h.un,
      (hc.tendsto (a,0)).eventually_lt_const hk] with z hu hneg hv
    refine ⟨_,hu,?_⟩
    have hh:=a.Vary.sample z.1 z.1.u z.2
    rw [Rectangle.sample,sub_self,mul_zero,zero_mul,zero_mul,zero_add] at hh
    exact hh.trans_lt (mul_neg_of_pos_of_neg hv hneg)
  obtain ⟨x,hx,hy⟩:=exists_between he
  have hn:=hy.trans h.2.2.1
  have hc:Continuous (fun z=>F z x):=by unfold F Rectangle.residual;fun_prop
  have hv:F (a,0) x<0:=by
    simp only [F,zero_mul,add_zero,Rectangle.sample]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.1.1 (sub_neg.mpr hx)) (sub_pos.mpr hy))
      (sub_pos.mpr (hn.trans h.wp))
  exact (hc.continuousAt.eventually_lt_const hv).mono fun _ hn' _=>⟨_,hn,hn'⟩
theorem Plateau.lower_near (h:a.Plateau) (hr:a.Rich) (hc:A*a.B^3≤a.C):
    ∀ᶠ z:Steps in 𝓝 (a,0),0≤z.2 → A*z.1.B^3≤z.1.C → A*(z.1.B+z.2*a.db)^3≤z.1.C+z.2*a.dc:=by
  rcases hc.eq_or_lt with he|he
  · let J:=fun z:Steps=>a.dc-A*a.db*(3*z.1.B^2+3*z.1.B*z.2*a.db+(z.2*a.db)^2)
    have hk:Continuous J:=by unfold J;fun_prop
    have hv:0<J (a,0):=by
      have hh:J (a,0)= -a.C*a.M:=by unfold J dc db;dsimp;rw [←he];ring
      rw [hh];exact mul_pos_of_neg_of_neg (neg_neg_of_pos h.cp) hr.west
    filter_upwards [hk.continuousAt.eventually_const_lt hv] with z hj ht hb
    have e:z.1.C+z.2*a.dc-A*(z.1.B+z.2*a.db)^3=z.1.C-A*z.1.B^3+z.2*J z:=by unfold J;ring
    exact sub_nonneg.mp (e.symm ▸ add_nonneg (sub_nonneg.mpr hb) (mul_nonneg ht hj.le))
  have hi:Continuous (fun z:Steps=>A*(z.1.B+z.2*a.db)^3):=by fun_prop
  have hh:Continuous (fun z:Steps=>z.1.C+z.2*a.dc):=by fun_prop
  exact ((hi.continuousAt (x:=(a,0))).eventually_lt hh.continuousAt (by simpa)).mono fun _ h _ _=>h.le
theorem Plateau.opening (h:a.Plateau) (hr:a.Rich) (hl:0<a.Λ) (hc:A*a.B^3≤a.C):
    ∃δ>(0:ℝ),∀ᶠ b in 𝓝 a,∀r∈Ioc 0 δ,b.Valid → A*b.B^3≤b.C →
      (1/2< b.Δ+r*a.de ∧ ∃z,a.Vary.Fits b r z ∧ A*z.B^3≤z.C):=by
  have hp:Continuous (fun z:Steps=>z.1.C+z.2*a.dc):=by fun_prop
  have hv:Continuous (fun z:Steps=>z.1.Δ+z.2*a.de):=by fun_prop
  have hh:1/2<a.Δ:=by linarith only [hr.2.2]
  have ha:∀ᶠ z:Steps in 𝓝 (a,0),0<z.1.C+z.2*a.dc ∧ 1/2<z.1.Δ+z.2*a.de:=
    (hp.continuousAt.eventually_const_lt (by simpa using h.cp)).and (hv.continuousAt.eventually_const_lt (by simpa using hh))
  obtain ⟨W,hW,U,hU,hk⟩:=mem_nhds_prod_iff.mp (ha.and ((h.sample_near hl).and (h.lower_near hr hc)))
  obtain ⟨l,r,hz,hsub⟩:=mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨δ,hd,hd'⟩:=exists_between hz.2
  refine ⟨δ,hd,?_⟩
  filter_upwards [hW] with b hb s hs he hc
  obtain ⟨⟨hC,hD⟩,hi,hj⟩:=hk (show (b,s)∈W ×ˢ U from ⟨hb,hsub ⟨hz.1.trans hs.1,hs.2.trans_lt hd'⟩⟩)
  obtain ⟨x,hx,hy⟩:=hi hs.1
  obtain ⟨y,hy⟩:=Rectangle.split_of_sample he.1 hC (lt_trans (by norm_num) hD) hx hy
  exact ⟨hD,y,hy,by rw [hy.2.2.2.1,hy.2.2.2.2.1];exact hj hs.1.le hc⟩
end Sheet
end Chambers.Sct.Inlet
