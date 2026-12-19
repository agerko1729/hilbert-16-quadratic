import RockWide261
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
theorem loosen (hf:Flat f) (h:Roof (loose f) (m+offset f))
    (u:Retention.Affine) {z:ℝ→Plane} (hz:Tendsto z (𝓝[>] 0) (𝓝 m)):
    ∀ᶠ t in 𝓝[>] (0:ℝ),Roof (loose (Perturb.deform f u t)) (z t+offset (Perturb.deform f u t)):=by
  let g:=Perturb.deform f u
  have he:Tendsto g (𝓝[>] 0) (𝓝 f):=Perturb.deform_limit u
  have hc:Continuous (fun w:Coeff=>(loose w).g):=by unfold loose;fun_prop
  have hd:Continuous (fun w:Coeff×Plane=>(w.2+offset w.1).2):=by unfold offset;fun_prop
  have hj:=he.prodMk_nhds hz
  have ht:∀ᶠ t in 𝓝[>] (0:ℝ),0<f 4 → 0<tr (g t) (z t):=by
    by_cases hn:0<f 4
    · have hm:=h.side hn
      rw [loose_tr hf] at hm
      exact (hj.eventually (Zeros.tr_continuous.continuousAt.eventually_const_lt hm)).mono fun _ hv _=>hv
    exact Eventually.of_forall fun _ hv=>(hn hv).elim
  filter_upwards [he.eventually (hc.continuousAt.eventually_const_lt h.green),
    hj.eventually (hd.continuousAt.eventually_const_lt h.high),ht] with t ha hb ht
  have he:Flat (g t):=hf
  exact ⟨h.left,h.right,h.strong,ha,hb,fun hn=>(loose_tr he _).symm ▸ ht hn⟩
theorem ceiling_of_loose (hf:Flat f) (h:Roof (loose f) (m+offset f)):Ceiling (field f) m:=by
  by_contra! he
  have hx: (3:ℕ∞)≤((field f).nest m).encard:=by
    change ¬ ((field f).nest m).encard≤2 at he
    exact le_of_not_gt (fun hs=>he ((ENat.lt_add_one_iff (by simp:(2:ℕ∞)≠⊤)).mp hs))
  obtain ⟨u,z,hz,hc,hg⟩:=Retention.one_nest_physical (n:=3) (by decide) hx
  have ht:Tendsto z (𝓝[>] 0) (𝓝 m):=hz ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨a,ha,hb⟩:=((loosen hf h u ht).and hg).exists
  let g:=Perturb.deform f u a
  have hd:3≤((field g).hyperbolicNest (z a)).encard:=hb
  have hv:Affine.occupied g (z a):=encard_ne_zero.mp (ne_of_gt
    (((by norm_num:(0:ℕ∞)<3).trans_le hd).trans_le (encard_mono (fun _ e=>e.1))))
  exact push_limit (f:=g) hf ha ((field_eval ..).symm.trans (Affine.occupied_good hv).1) hd
theorem Roof.ceiling (h:Roof p m):Ceiling (field p.make) m:=by
  apply ceiling_of_loose ⟨rfl,rfl,rfl⟩
  have ha:loose p.make=p:=by simp [loose,Raw.make,vel,hom]
  have hb:offset p.make=0:=rfl
  rwa [ha,hb,add_zero]
theorem Canopy.roof (h:Canopy p m):Roof p m:=⟨h.left,h.right,h.strict.le,h.green,h.high,h.side⟩
variable {s:ℝ}
theorem Roof.near (h:Roof p m) (s:ℝ):∀ᶠ a in 𝓝 (0:ℝ),Roof (shift p m (s*a)) (move m (s*a)):=by
  have hg:Continuous (fun a=>(shift p m (s*a)).g):=by unfold shift;fun_prop
  have ht:Continuous (fun a=>tr (shift p m (s*a)).make (move m (s*a))):=by
    simp [shift,move,tr,Raw.make];fun_prop
  have hf:∀ᶠ a in 𝓝 (0:ℝ),0<p.B → 0<tr (shift p m (s*a)).make (move m (s*a)):=by
    by_cases he:0<p.B
    · exact (ht.continuousAt.eventually_const_lt (by simpa using h.side he)).mono fun _ hx _=>hx
    exact Eventually.of_forall fun _ hx=>(he hx).elim
  filter_upwards [hf,hg.continuousAt.eventually_const_lt (show 0<(shift p m (s*0)).g by simpa using h.green)]
    with a ha hb
  exact ⟨h.left,h.right,h.strong,hb,h.high,ha⟩
theorem Roof.bound (h:Roof p m) (hs:s^2=1):
    ∀ᶠ a in 𝓝 (0:ℝ),Ceiling (field (Wheel.bias (source p m s) a)) 0:=by
  have hz:s≠0:=by rintro rfl;norm_num at hs
  filter_upwards [h.near s] with a ha
  apply Ceiling.unscale hz
  apply Ceiling.unpush (apply_shift (p:=p) (m:=m) hs a)
  rw [Affine.act_zero,zero_add];exact ha.ceiling
end Chambers.Rock