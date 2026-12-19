import RockLoose261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Rock
open FourCycles Confinement One.Stable Ascend
open Perturb (coefficients)
open Offset (Raw)
open Tests (Ceiling chart spec)
variable {p:Raw} {F:FourCycles.Field} {m:Plane} {x y:ℝ}
variable {f:Coeff} {l u r:ℝ}
open Chambers.Affine (act Pushes Id2)
theorem widen (h:Roof p m):∃ᶠ z:ℝ×ℝ in 𝓝 (0,0),
    z.2≤0 ∧ p.B+z.2≠0 ∧
    0<(1-p.q)*(1+2*p.q)^2*(p.C+z.1)+p.q*(1+p.q)*(p.B+z.2)^2:=by
  have hp:0<1+2*p.q:=by linarith only [h.left]
  have hq:0<1-p.q:=by linarith only [h.right]
  let score:=fun a b:ℝ=>(1-p.q)*(1+2*p.q)^2*(p.C+a)+p.q*(1+p.q)*(p.B+b)^2
  have hk (a:ℝ) (ha:0<a):0<score a 0:=by
    have hh:=h.strong
    change 0≤(1-p.q)*(1+2*p.q)^2*p.C+p.q*(1+p.q)*p.B^2 at hh
    unfold score
    linarith only [hh,mul_pos (mul_pos hq (sq_pos_of_pos hp)) ha]
  rw [frequently_iff]
  intro U hU
  have hi:∀ᶠ a in 𝓝 (0:ℝ),∀ᶠ b in 𝓝 (0:ℝ),U (a,b):=by
    have hh:∀ᶠ a in 𝓝 (0:ℝ),∀ᶠ z in 𝓝 (a,0),U z:=
      (continuousAt_id.prodMk continuousAt_const).eventually (eventually_eventually_nhds.mpr hU)
    exact hh.mono fun a ha=>(continuousAt_const.prodMk continuousAt_id).eventually ha
  obtain ⟨a,ha,hA⟩:=(eventually_mem_nhdsWithin.and (hi.filter_mono (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))).exists
  by_cases ht:p.B=0
  · have hc:Continuous (score a):=by unfold score;fun_prop
    obtain ⟨b,hb,hB,hg⟩:=(eventually_mem_nhdsWithin.and ((hA.and (hc.continuousAt.eventually_const_lt (hk a ha))).filter_mono
      (show 𝓝[<] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))).exists
    exact ⟨(a,b),hB,hb.le,by simpa [ht] using (show b<0 from hb).ne,hg⟩
  exact ⟨(a,0),hA.self_of_nhds,le_rfl,by simpa using ht,hk a ha⟩
theorem push_limit (he:Flat f) (hr:Roof (loose f) (m+offset f)) (hz:vel f m=0):
    ¬3≤((field f).hyperbolicNest m).encard:=by
  intro hh
  have ht:Tendsto (fun z:ℝ×ℝ=>gain f m z.1 z.2) (𝓝 (0,0)) (𝓝 f):=by
    simpa using (gain_reg f m).tendsto (0,0)
  have hv:∀ᶠ g in 𝓝 f,0<f 4 → 0<tr g m:=by
    by_cases h:0<f 4
    · have hq:=hr.side h
      rw [loose_tr he] at hq
      exact ((Zeros.tr_continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually_const_lt hq).mono fun _ hv _=>hv
    exact Eventually.of_forall fun _ hv=>(h hv).elim
  obtain ⟨z,⟨hb,hn,hg⟩,hv,hu⟩:=((widen hr).and_eventually (ht.eventually (hv.and (hyper_lower hh)))).exists
  let g:=gain f m z.1 z.2
  have h:Flat g:=he
  have ht:Canopy (loose g) (m+offset g):=by
    refine ⟨hr.left,hr.right,hg,hr.green,hn,hr.high,fun hk=>?_⟩
    rw [loose_tr h]
    change 0<f 4+z.2 at hk
    exact hv (by linarith only [hb,hk])
  have h₂:Ceiling (field g) m:=Ceiling.unpush (extract h) (by rw [Affine.act_id];exact ht.ceiling)
  have ht: (3:ℕ∞)≤2:=(hu (gain_zero_at hz _ _)).trans h₂
  norm_num at ht
end Chambers.Rock