import SkiesEchoExit261
import SkiesEchoFew261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Echo
open Chambers.Affine Trine Wheel
variable {p C R:ℝ} {x y:Box}
variable {w:Data}
theorem shear (h:Base p x) (C:ℝ):(data p C x).m=C^2*r p*(t p x-1):=by
  have hv:=h.aligned
  unfold data cut Data.m Data.N
  dsimp only
  simp only [k,r,T] at hv ⊢
  linear_combination -C^2*hv
structure Peak (p:ℝ) (x:Box):Prop extends Base p x where
  active:1<t p x
  sign:0<L p x
theorem Peak.high (h:Peak p x):Range p x:=⟨h.toBase,zero_lt_one.trans h.active,
  width h.toBase (zero_lt_one.trans h.active) h.sign.le⟩
theorem Peak.gains (h:Peak p x):0<gain p x:=by
  have he:=h.high.width
  rw [←gain_eq h.toBase] at he
  exact pos_of_mul_pos_left he (mul_pos h.ap h.gap).le
theorem Peak.clean (h:Peak p x) (hc:0<C):Hopf.Clean (data p C x).f (data p C x).q:=by
  apply positive_clean (h.roots hc) (h.weak hc) (h.high.south hc) (ellpos hc h.toBase h.sign)
  rw [shear h.toBase]
  exact mul_pos (mul_pos (sq_pos_of_pos hc) h.rp) (sub_pos.mpr h.active)
theorem Peak.lift (h:Peak p x) (hc:0<C):Lifted (-1) (data p C x):=
  lift_clean (h.roots hc) (by norm_num) (ellpos hc h.toBase h.sign).ne' (h.clean hc)
theorem raised (hc:0<C) (hx:x∈area p C):Lifted (-1) (data p C x):=by
  apply lift_clean (hx.1.roots hc) (by norm_num) (ellpos hc hx.1.toBase hx.2.1).ne'
  rw [Data.zenith];exact hx.2.2
def Summit (w:Data):=∃p C x,0<C ∧ Peak p x ∧ Lane (-1) w (data p C x)
theorem Summit.prepend {z:Data} (h:Summit z) (he:Lane (-1) w z):Summit w:=by
  obtain ⟨p,C,x,hc,hp,hh⟩:=h
  exact ⟨_,_,_,hc,hp,he.trans hh⟩
theorem linked (hc:0<C) (hx:x∈area p C):Summit (data p C x):=by
  obtain ⟨y,hy,hb⟩:=escape hc hx
  have hv:=hy.1.target_mem
  have hu:Lane (-1) (data p C x) (data p C y):=maps hc (A:=area p C) (fun _ h=>⟨h.1.toBase,raised hc h⟩) hy.1
  exact ⟨p,C,y,hc,⟨hv.1.toBase,hb,hv.2.1⟩,hu⟩
theorem clear_summit (h:w.Roots) (hu:test w≤0) (he:0<ell w) (hs:Hopf.Clean w.f w.q):Summit w:=by
  have hh:H w<0:=lt_of_not_ge fun ht=>(show Land w from ⟨h,hs.trace,hu,ht⟩).ell.not_gt he
  let x:=point w
  let p:=w.k-1
  have hx:Base p x:=base h
  have hk:data p w.C x=w:=back h hs.trace
  have h₁:=hx.idH h.hC
  have h₃:=hx.idL h.hC
  rw [hk] at h₁ h₃
  have hv:0<t p x:=pos_of_mul_neg_right (h₁.symm.trans_lt hh) (neg_nonpos.mpr h.hC.le)
  rw [coeff h,h₃] at he
  have ht:0<L p x:=pos_of_mul_pos_right he (mul_pos h.hC (span_pos h)).le
  have hr:Clear p w.C x:=by unfold Clear;rw [hk];rwa [Data.zenith] at hs
  rw [←hk]
  rcases le_or_gt (t p x) 1 with ha|ha
  · exact linked h.hC ⟨prepare hx hv ha ht.le,ht,hr⟩
  have hd:Peak p x:=⟨hx,ha,ht⟩
  exact ⟨_,_,_,h.hC,hd,JoinedIn.refl (hd.lift h.hC)⟩
end Chambers.Skies.Median.Coast.Wave.Echo