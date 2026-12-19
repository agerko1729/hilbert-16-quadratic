import PorticoQuartic261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {G:ℝ→Coeff} {d:Coeff} {Z:Plane→ℝ}
lemma along (j:Current f d Z K) (h:Guard f K) (hf:SimpleZeros f) (hg:(zeros f).Finite) (hs:Spark f K)
    (ht:G t=f) (ha:HasDerivAt G d t):∀ᶠs in 𝓝[<] t,(0:Plane)∈(field (G s)).good→Fall (G s):=by
  obtain ⟨V,hV⟩:=j.lift h hf hg
  let k:=fun s=>(t-s,slope G t s)
  have hk:Tendsto k (𝓝[<] t) (𝓝 (0,d)):=by
    have hb:Tendsto (fun s:ℝ=>t-s) (𝓝[<] t) (𝓝 0):=by
      have he:Continuous (fun s:ℝ=>t-s):=by fun_prop
      simpa using (he.tendsto t).mono_left (nhdsWithin_le_nhds (s:=Iio t))
    exact hb.prodMk_nhds ((hasDerivAt_iff_tendsto_slope.mp ha).mono_left (nhdsWithin_mono _ (fun _ h=>(show _<t from h).ne)))
  filter_upwards [hk.eventually (hV.fall h hg hs),eventually_mem_nhdsWithin] with s hh h'
  have he:path f (k s)=G s:=by
    unfold path k
    simp only [slope_def_module,ht]
    rw [show t-s= -(s-t) by ring,neg_smul,smul_inv_smul₀ (sub_ne_zero.mpr (show s<t from h').ne)]
    abel
  rw [he] at hh;exact hh (sub_pos.mpr h')
lemma line_finite (h:Guard f K) (hp:p≠0):{q∈rim K|wedge p q=0}.Finite:=by
  obtain ⟨a,ha,ha'⟩:=h.point hp
  obtain ⟨b,hb,hb'⟩:=h.point (neg_ne_zero.mpr hp)
  apply (Set.toFinite {a • p,b • (-p)}).subset
  rintro q ⟨hq,hv⟩
  obtain ⟨r,hr⟩:=Equator.proportional hp hv
  have hn:r≠0:=by intro he;rw [he,zero_smul] at hr;exact h.nonzero hq.1 hr
  rcases lt_or_gt_of_ne hn with hs|hs
  · right
    exact rim_ray hb' hq ⟨-r/b,div_pos (neg_pos.mpr hs) hb,by rw [smul_smul,div_mul_cancel₀ _ hb.ne',neg_smul,smul_neg,neg_neg,hr]⟩
  left
  exact rim_ray ha' hq ⟨r/a,div_pos hs ha,by rw [smul_smul,div_mul_cancel₀ _ ha.ne',hr]⟩
namespace Data
variable {u z:Data} {r:ℝ}
lemma current (h:Guard (model u) K) (hw:∀p,0≤cost u z r p)
    (hn:∃v w:Plane,v≠0 ∧ w≠0 ∧ ∀p,cost u z r p=0→wedge v p=0 ∨ wedge w p=0)
    (ht:∀p∈rim K,vel (model u) p=0→cost u z r p=0 ∧ p.2≠0):
    Current (model u) (delta z) (pose (torsion u z r) r) K:=by
  refine ⟨factor,pose_D,fun p=>by rw [formula];exact hw p,?_,?_⟩
  · obtain ⟨v,w,hv,hw,hh⟩:=hn
    refine ((line_finite h hv).union (line_finite h hw)).subset ?_
    rintro p ⟨hp,he⟩
    rw [formula] at he
    exact (hh p he).elim (fun ha=>.inl ⟨hp,ha⟩) (fun ha=>.inr ⟨hp,ha⟩)
  intro p hp he
  obtain ⟨hh,hi⟩:=ht _ hp he
  rw [←formula,flux,trace,he] at hh
  simp only [wedge,Prod.fst_zero,Prod.snd_zero,mul_zero,sub_zero,map_zero,zero_add] at hh
  exact (mul_eq_zero.mp hh).resolve_left hi
def one (t:ℝ):Data:=((1,-4*t),(3*t^2,0))
lemma first_cost:cost u (one x) 0 p=p.2^2*(p.1-x*p.2)^2:=by unfold cost one a b c Data.d;ring
def two (u:Data) (t s:ℝ):Data:=
  ((a u*(t^2+s^2+4*t*s+1)-c u,-4*a u*t*s*(t+s)),(3*a u*(t*s)^2-c u,3*b u+2*Data.d u-1+6*a u*(t+s)))
lemma second_cost:cost u (-two u x y) (-1) p= -a u*(p.1-x*p.2)^2*(p.1-y*p.2)^2:=by
  simp [cost,two,a,b,c,Data.d];ring
end Data
end Chambers.Portico
