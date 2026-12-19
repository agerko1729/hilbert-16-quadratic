import AscendDunePress261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Press
open FourCycles (Params)
open Ascend (Base LargerSide)
open Ascend.Dune (Sun)
open Pull (edit edited shift expand upper_rem)
variable {p:Params} (u:Flight p)
theorem preceding (hp:Sun p) (h₀:p.R p.A=0) {i b:ℝ} (hi:i^2=1) (hb:0<b) :
    ∃a d M,0<d ∧ 0<M ∧ ∀c,0<c→∀t:Params,LargerSide t → t.q=p.q → t.C≤p.C →
      t.A=p.A+i*c*(V p).1 → t.e≤p.e+c*(i*(V p).2.1+d) →
      t.j+c^2*M<p.j+c*(i*(V p).2.2-b) →
      ∃v:Canopy t,v.tangent=edited u.tangent (leaning u a) (i*c) := by
  obtain ⟨a,d,hd,ha⟩:=allowance u hb
  let f:=leaning u (-i*a)
  let g:=rocking u (-i*a)
  let r:=drift p (-i*b) (-i*d)
  obtain ⟨B,hB⟩:=change_bound u (-i*a)
  obtain ⟨M,hM,hr⟩:=upper_rem p r B
  refine ⟨-i*a,d,M,hd,hM,?_⟩
  intro c hc t ht hq hC hA he hj
  obtain ⟨h₁,h₂⟩ := edit (g:=f) (i*c) u.tangent_bound u.end_high (fun y hy => (hB y hy).1)
  obtain ⟨h₃,h₄⟩ := edit (g:=g) (i*c) u.ratio_bound u.ratioTerm_high (fun y hy => (hB y hy).2)
  have hk:t.k=p.k:=by unfold Params.k;rw [hq]
  have hs:=(u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg).2.2.1
  refine ⟨⟨ht,slope u.b,hk.symm ▸ hs,edited u.tangent f (i*c),edited u.ratioTerm g (i*c),?_,h₁,h₃,h₂,h₄,?_⟩,rfl⟩
  · intro y hy
    apply ((u.tangent_rate hy).fun_add ((sun_rate u hp h₀ hy (-i*a)).const_mul (i*c))).congr_deriv
    unfold edited g;ring
  intro y hy
  let m:=u.tangent y
  let n:=u.ratioTerm y
  let w:=Pull.shift p r (i*c)
  have he':t.e≤w.e:=by
    apply he.trans_eq
    change p.e+_=p.e+i*c*((V p).2.1- -i*d)
    linear_combination -c*d*hi
  have hj':t.j+c^2*M<w.j:=by
    apply hj.trans_eq
    change p.j+_=p.j+i*c*((V p).2.2+ -i*b)
    linear_combination c*b*hi
  have hq':t.q=w.q:=hq
  have hA':t.A=w.A:=hA
  have hC':t.C≤w.C:=hC
  have hx (m n : ℝ) : res t m y-n*Flight.run t m y+c^2*M<res w m y-n*Flight.run w m y := by
    unfold res Flight.run off dip Sky.g Params.k
    rw [hq',hA']
    linarith only [hj',mul_le_mul_of_nonneg_right he' hy.le,mul_le_mul_of_nonneg_right hC' (sq_nonneg y)]
  apply sub_neg.mp
  suffices he : res w (m+i*c*f y) y-(n+i*c*g y)*Flight.run w (m+i*c*f y) y≤c^2*M by
    unfold edited
    exact lt_of_add_lt_add_right (by simpa only [zero_add] using ((hx _ _).trans_le he))
  rw [show w=Pull.shift p r (i*c) from rfl,expand,mul_pow,hi,one_mul]
  have hz : n*Flight.run p m y=res p m y := div_mul_cancel₀ _ (u.run_pos hy).ne'
  rw [hz,show r=drift p (-i*b) (-i*d) from rfl]
  unfold f g
  rw [change_rate u (-i*a) (-i*b) (-i*d) hy]
  have hh := hr (leaning u (-i*a) y) (rocking u (-i*a) y) y hy (hB y hy).1 (hB y hy).2
  have hn : 0≤b-d*y+(1+y)*a*bendK p 0 (u.sheet y) := by
    have hk := ha _ (u.sheet_mem hy)
    change d≤b*(1-Flight.wing y)+a*bendK p 0 (u.sheet y) at hk
    rw [Flight.wing_id hy] at hk
    have hg := mul_le_mul_of_nonneg_left hk (show 0≤1+y by positivity)
    field_simp at hg
    linarith only [hg,hd]
  have hj:i*c*(-i*b- -i*d*y+(1+y)*(-i*a)*bendK p 0 (u.sheet y))=
      -c*(b-d*y+(1+y)*a*bendK p 0 (u.sheet y)) := by
    linear_combination -c*(b-d*y+(1+y)*a*bendK p 0 (u.sheet y))*hi
  rw [hj]
  unfold r at hh
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg c),mul_nonneg hc.le hn]
end Chambers.Bautin.Sky.Press
