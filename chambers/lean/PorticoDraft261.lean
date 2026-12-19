import PorticoAsh261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {G:ℝ→Coeff} {d:Coeff} {Z:Plane→ℝ}
def Draft (g d:Coeff):=∃ᶠk in 𝓝 ((0,d):Key),0<k.1 ∧ Alone (path g k)
lemma draft (ht:G t=g) (ha:HasDerivAt G d t)
    (he:∃ᶠs in 𝓝[<] t,∃ᶠw in 𝓝 (G s),Alone w):Draft g d:=by
  let k:=fun s=>(t-s,slope G t s)
  have hk:Tendsto k (𝓝[<] t) (𝓝 (0,d)):=by
    have hb:Tendsto (fun s:ℝ=>t-s) (𝓝[<] t) (𝓝 0):=by
      have he:Continuous (fun s:ℝ=>t-s):=by fun_prop
      simpa using (he.tendsto t).mono_left (nhdsWithin_le_nhds (s:=Iio t))
    exact hb.prodMk_nhds ((hasDerivAt_iff_tendsto_slope.mp ha).mono_left (nhdsWithin_mono _ (fun _ h=>(show _<t from h).ne)))
  intro hn
  obtain ⟨s,hs,hi,h'⟩:=(he.and_eventually ((hk.eventually (eventually_eventually_nhds.mpr hn)).and eventually_mem_nhdsWithin)).exists
  let L:=fun w:Coeff=>(t-s,(s-t)⁻¹ • (w-g))
  have hL:Continuous L:=by unfold L;fun_prop
  have h₁:L (G s)=k s:=by unfold L k;rw [slope_def_module,ht]
  rw [←h₁] at hi
  obtain ⟨a,hb,hc⟩:=(hs.and_eventually ((hL.tendsto _).eventually hi)).exists
  apply hc
  have hh:path g (L a)=a:=by
    unfold path L
    simp only
    rw [show t-s= -(s-t) by ring,neg_smul,smul_inv_smul₀ (sub_ne_zero.mpr (show s<t from h').ne)]
    abel
  exact ⟨sub_pos.mpr h',hh.symm ▸ hb⟩
lemma Draft.knot (h:Draft g d) (e:Guard g K) (hr:Corners.Room g 0) (hc:Current g d Z K) (hp:p∈rim K):vel g p≠0:=by
  intro he
  obtain ⟨_,⟨hs,hg⟩,hn⟩:=(h.and_eventually (hc.obstacle e hr hp he)).exists
  exact hn hs hg
lemma Draft.dim (h:Draft g d) (e:Guard g K) (hr:Corners.Room g 0) (hc:Current g d Z K):¬Spark g K:=by
  intro he
  have hf:=Zeros.finite (leading_of_good_infinity hr.inf) hr.simple
  obtain ⟨V,hV⟩:=hc.lift e hr.simple hf
  obtain ⟨_,⟨hs,hg⟩,hn⟩:=(h.and_eventually (hV.fall e hf he)).exists
  exact hg.safe (hn hs hg.good)
lemma loop_guard (hr:Corners.Room f 0) (ha:Wheel.Rotor f) (hc:circuit f):
    ∃K,Guard f K ∧ Carrier f K ∧ ∃p∈rim K,vel f p=0:=by
  obtain ⟨N⟩:=network_of_circuit hc
  obtain ⟨p,K,hp,hf,hk,ht⟩:=anchored_network (N.interior hr.inf (by rw [hr.low];norm_num)) hr.simple hr.inf hr.zero hr.det
  have he:=hr.unique hp (focus_index hf).le
  subst p;exact ⟨K,hk.guard ha hr.det,hk.toCarrier,(hk.guard ha hr.det).knot ht⟩
namespace Data
variable {u z:Data} {s:ℝ}
def Sentinel (u z:Data) (s:ℝ):= (∀p,0≤cost u z s p) ∧
  (∃v w : Plane,v≠0 ∧ w≠0 ∧ ∀p,cost u z s p=0 →wedge v p=0 ∨ wedge w p=0) ∧
  (∀p,vel (model u) p=0→p≠0→Hinge.Fair (model u) 0 p→cost u z s p=0)
lemma unloop (hl:Open u) (ht:Taut (model u) 0) (ha:a u≠0) (he:Sentinel u z s)
    (hd:Draft (model u) (delta z)):¬circuit (model u):=by
  intro hh
  obtain ⟨K,hg,hk,p,hp,hv⟩:=loop_guard (home hl) rot hh
  refine hd.knot (Z:=pose (torsion u z s) s) hg (home hl) ?_ hp hv
  apply current hg he.1 he.2.1
  intro q hq hz
  have hi:Hinge.Aligned (model u) q:=by
    intro v hn h
    have hH:=ht v hn h
    rw [pivot] at hH
    exact Rotor.plane hn h hg hk (right_ne_zero_of_mul (Rotor.side hn h hl).ne) hH hq.1
  refine ⟨he.2.2 q hz (hg.nonzero hq.1) (hi.fair (home hl) rot.rot hz (hg.nonzero hq.1)),?_⟩
  exact fun h=>hg.nonzero hq.1 (no_flat ha hz (trace.trans h))
end Data
end Chambers.Portico
