import WallGarden261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall.Params
variable {p:Params} {e L:ℝ}
theorem advancing {f g:ℝ→ℝ} {a b:ℝ} (ha:HasDerivAt f a 0) (hb:HasDerivAt g b 0)
    (h:f 0≤g 0) (hd:f 0=g 0 → a<b):∀ᶠ t in 𝓝[>] (0:ℝ),f t≤g t:=by
  rcases h.eq_or_lt with he|hh
  · filter_upwards [improves (hb.sub ha) (sub_pos.mpr (hd he))] with t ht
    simp only [Pi.sub_apply,he,sub_self] at ht;exact (sub_pos.mp ht).le
  exact ((ha.continuousAt.eventually_lt hb.continuousAt hh).filter_mono nhdsWithin_le_nhds).mono fun _ ht=>ht.le
theorem Track.dbounty (p:Params):HasDerivAt (fun t=>(p.path t).bounty) (-2*(p.k*p.di)) 0:=by
  apply ((p.path_k.pow 2).const_add 1).congr_deriv
  rw [path₀];ring
theorem Track.mass_step (h:Track p) {g:ℝ→ℝ} {d:ℕ} (he:0<e)
    (hg:HasDerivAt g ((d:ℝ)*p.c*g 0) 0) (hf:e*p.bounty*p.N^d≤g 0):
    ∀ᶠt in 𝓝[>] (0:ℝ),e*(p.path t).bounty*(p.path t).N^d≤g t:=by
  have hd:HasDerivAt (fun t=>(p.path t).N^d) ((d:ℝ)*p.c*p.N^d) 0:=by
    apply (h.dN.pow d).congr_deriv
    rw [path₀];cases d <;>simp [pow_succ];ring
  apply advancing (((Track.dbounty p).const_mul e).mul hd) hg
  · simpa only [Pi.mul_apply,path₀] using hf
  intro hh
  simp only [Pi.mul_apply,path₀] at hh ⊢
  rw [←hh]
  have hv:=mul_pos (mul_pos he h.rim.force) (pow_pos (zero_lt_one.trans h.rim.high) d)
  nlinarith only [hv]
theorem Track.width_step (h:Track p) (hf:Frame e L p):
    ∀ᶠt in 𝓝[>] (0:ℝ),e*(p.path t).N^2≤(p.path t).width^2:=by
  have hw:HasDerivAt (fun t=>(p.path t).width) (p.c*p.width+3*p.i*p.A) 0:=by
    apply ((p.path_i.const_mul 3).sub h.dN).congr_deriv
    unfold width di;ring
  apply advancing ((h.dN.pow 2).const_mul e) (hw.pow 2)
  · simpa [path₀] using hf.edge
  intro hh
  simp only [Pi.pow_apply,path₀] at hh ⊢
  have ha:0<p.A*p.width:=pos_of_mul_pos_right (by nlinarith only [mul_pos h.rim.drift h.rim.trace]) (sq_nonneg p.k)
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  nlinarith only [mul_pos h.center ha,congrArg (fun a=>a*p.c) hh]
theorem Track.roof (h:Track p) (hg: |p.k| < |p.v|) (hf:Frame e L p) (hL:3<L):
    ∀ᶠt in 𝓝[>] (0:ℝ),(p.path t).N≤L:=by
  apply advancing h.dN (hasDerivAt_const 0 L) (by rw [path₀];exact hf.upper)
  intro hh;rw [path₀] at hh
  rcases h.signs with ⟨hk,hv,hb⟩|⟨hk,hv,hb⟩
  · unfold N i at hh;unfold i at hb;linarith only [hk,hh,hL,hb]
  rw [abs_of_neg hk,abs_of_neg (hv.trans_lt hk)] at hg
  have ht:p.c<0:=mul_neg_of_pos_of_neg (mul_pos (by norm_num) h.pos) (by linarith only [hg])
  exact mul_neg_of_neg_of_pos ht (zero_lt_one.trans h.rim.high)
theorem Track.keeps (h:Track p) (hg: |p.k| < |p.v|) (hf:Frame e L p) (he:0<e) (hL:3<L):
    ∀ᶠt in 𝓝[>] (0:ℝ),Frame e L (p.path t):=by
  have hm:HasDerivAt (fun t=>(p.path t).M) ((2:ℕ)*p.c*(p.path 0).M) 0:=by
    simpa [path₀] using Track.dM (p:=p)
  have hd:HasDerivAt (fun t=>(p.path t).energy^2) ((4:ℕ)*p.c*(p.path 0).energy^2) 0:=by
    apply (h.energy_rate.pow 2).congr_deriv;rw [path₀];ring
  filter_upwards [h.roof hg hf hL,h.width_step hf,h.mass_step (d:=2) he hm (by simp only [path₀];exact hf.mass),
    h.mass_step (d:=4) he hd (by simp only [path₀];exact hf.distance)] with t hu ht hm hd
  exact ⟨hu,ht,hm,hd⟩
end Chambers.Sct.Hold.Wall.Params