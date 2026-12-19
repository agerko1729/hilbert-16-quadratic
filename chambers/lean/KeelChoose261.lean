import KeelArc261

/-! A simple side at a merger admits either
    sign of pressure according to the
    frequent one-sided curvature. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
open Ascend.Motion (col)
namespace Cusp
variable {σ:ℝ} {d:Site}
def Sign (a:Site→Plane) (σ:ℝ) (w:Site):=∃ s,Solo a w s ∧ 0≤σ*bend a (s,w)
def test (a:Site→Plane) (σ b:ℝ) (u:Node):=σ*D a u-b*dr a u
theorem tilt_test (hg:AnalyticAt ℝ (D a) (x,v)) (hd:σ*col (D a) (0,d) (x,v)<0):
    ∃ ε>0,∀ᶠ u:Node×ℝ in 𝓝 ((x,v),0),0<u.2 →
      test a σ ε (u.1.1,line d (u.1.2,u.2))<test a σ ε u.1 ∧
      test a σ 0 (u.1.1,line d (u.1.2,u.2))<test a σ 0 u.1:=by
  let e(b:ℝ):=σ*col (D a) (0,d) (x,v)-b*col (dr a) (0,d) (x,v)
  have hc:Continuous e:=by unfold e;fun_prop
  have he:e 0<0:=by simpa [e] using hd
  obtain ⟨ε,hε,hh⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from eventually_mem_nhdsWithin).and
    ((hc.continuousAt.eventually_lt_const he).filter_mono nhdsWithin_le_nhds)).exists
  have hv(b:ℝ)(hf:e b<0):∀ᶠ u:Node×ℝ in 𝓝 ((x,v),0),0<u.2 →
      test a σ b (u.1.1,line d (u.1.2,u.2))<test a σ b u.1:=by
    have h':AnalyticAt ℝ (dr a) (x,v):=R_reg hg
    have h:AnalyticAt ℝ (test a σ b) (x,v):=(analyticAt_const.mul hg).sub (analyticAt_const.mul h')
    have hi:HasDerivAt (fun t=>test a σ b (x,line d (v,t))) (e b) 0:=by
      have hh:HasDerivAt (fun t=>(x,line d (v,t))) (0,d) 0:=(hasDerivAt_const (0:ℝ) x).prodMk (linear v d)
      have hu:(x,v)=(x,line d (v,0)):=by rw [(line_move v d).home]
      exact ((hg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hh hu).const_mul σ).fun_sub
        ((h'.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hh hu).const_mul b)
    exact descend h (hi.deriv.trans_lt hf)
  exact ⟨ε,hε,((hv ε hh).and (hv 0 he)).mono fun _ h ht=>⟨h.1 ht,h.2 ht⟩⟩

theorem shield (k:Peak v a) (hq:Fixed v) (ha:0<(decode v).α) (hb:2≤v.2.1) (h:Inner a v x)
    (hn:Follows a v x) (hσ:σ=1 ∨ σ= -1) (hd:σ*col (D a) (0,d) (x,v)<0):
    Part.Shield (Sign a σ) f a v d:=by
  apply Part.guarded k
  rintro y (⟨_,hh,_⟩|hh)
  · exact (ha.ne' hh).elim
  have he:=Strong.unit_unique k ha hq h.1 hh
  subst y
  obtain ⟨ε,hε,hg⟩:=tilt_test (k.at_hit h.1.1) hd
  obtain ⟨l,r,hr,hl,hu⟩:=box k ha h hn hq hε
  have ht:=isOpen_Ioo.mem_nhds hr
  filter_upwards [hg,continuousAt_fst.snd.eventually (hu.and (near k ha h hn hq hb ht)),
    continuousAt_fst.fst.eventually ht] with z hg hm hy hk
  obtain ⟨⟨_,s,hs,hv⟩,ht,hh⟩:=hk
  obtain ⟨h₁,h₂⟩:=hg ht
  have h₀:D a (z.1.1,line d (z.1.2,z.2))=0:=sub_eq_zero.mpr hh.1.fix
  simp only [test,h₀,hh.2,mul_zero,zero_mul,sub_zero,sub_pos] at h₁ h₂
  exact h₁.not_ge (hm.1.brace (hm.2 s hs.hit) hy hs hh.1.ray.pos hl hσ hv h₂)

theorem choose (k:Peak v a) (hf:Blocked f) (hc:Settle f v):
    ∃ σ:ℝ,(σ=1 ∨ σ= -1) ∧ Part.Holds (Sign a σ) f v:=by
  have hh:∃ᶠ w in 𝓝 v,(w.1=v.1 ∧ Label f w ∧ Sign a 1 w) ∨ (w.1=v.1 ∧ Label f w ∧ Sign a (-1) w):=by
    refine (hc.and_eventually k.place).mono ?_
    rintro w ⟨⟨hw,hl⟩,hh⟩
    obtain ⟨r,hr⟩:=(hh hl.1.place hl.2.target_mem).linked hl.2 hf.one
    rcases le_total 0 (bend a (r,w)) with h|h
    · exact .inl ⟨hw,hl,r,hr,by simpa using h⟩
    exact .inr ⟨hw,hl,r,hr,by simpa using h⟩
  rcases frequently_or_distrib.mp hh with h|h
  · exact ⟨1,.inl rfl,h⟩
  exact ⟨-1,.inr rfl,h⟩
end Cusp
end Chambers.Sct.Jump.Shoal.Keel