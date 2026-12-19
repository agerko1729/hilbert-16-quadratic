import SkiesGustKey261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Gust
open Chambers.Affine Trine Wave
variable {p C d s u:ℝ} {x y:Box} {w z:Data} {f:Coeff}
open Duet.Hyper.Data (mix)
def fixed (d:ℝ):=aligned d 1 2 1
theorem unify (hc:0<C) {a b:ℝ} (ha:b<a) (hb:0<b) (hd:d≠0):
    Holds d (aligned d C a b) f↔Holds d (fixed d) f:=by
  let A:=mix a 2
  let B:=mix b 1
  let E:=mix C 1
  let P:=fun u=>key d (A u) (B u)
  let F:=fun u=>aligned d (E u) (A u) (B u)
  have h₁ (u) (hu:u∈Icc 0 1):0<B u:=Echo.ramp hb zero_lt_one hu
  have h₂ (u) (hu:u∈Icc 0 1):B u<A u:=FourRoots.Row.mix_lt ha (by norm_num) hu
  have hk (u) (hu:u∈Icc 0 1):fairhome (P u) d (A u) (B u):=preferred (h₁ u hu) (h₂ u hu) hd
  have hh (u:ℝ) (hu:u∈Icc 0 1):Data.Smooth F u:=by
    have ha:A u≠0:=((h₁ u hu).trans (h₂ u hu)).ne'
    have hb:B u≠0:=(h₁ u hu).ne'
    have hg:P u+1≠0:=(add_pos (hk u hu).1 zero_lt_one).ne'
    have hv (m n:ℝ):ContinuousAt (mix m n) u:=by unfold mix;fun_prop
    have hA:ContinuousAt A u:=hv _ _
    have hB:ContinuousAt B u:=hv _ _
    have hE:ContinuousAt E u:=hv _ _
    have hP:ContinuousAt P u:=by unfold P key;fun_prop (disch:=assumption)
    change Data.Smooth (fun u=>level (E u) (A u) (B u) (P u)) u
    constructor <;>simp only [level,data,cut,home,Wave.a,Wave.b,Wave.c,k] <;>fun_prop (disch:=assumption)
  have hj:=hold_path (d:=d) (f:=f) zero_le_one hh (fun t ht=>good_home (Echo.ramp hc zero_lt_one ht) (h₂ t ht) (h₁ t ht) (hk t ht))
  simpa [F,E,A,B,mix,fixed] using hj
def Basis (d:ℝ) (f:Coeff):=Holds d (fixed d) f
theorem place (hc:0<C) (hx:Base p x) (ha:apt p d x) (ht:0<Wave.t p x):
    Holds d (data p C x) f↔Basis d f:=by
  obtain ⟨hp,hq⟩:=lower_to (f:=f) hc hx ha ht
  exact (hq.trans (localize hc hx.outer hx.gap hp)).trans (unify hc hx.outer hx.gap (left_ne_zero_of_mul hp.2.2.ne))
theorem bridge (h:w.Roots) (ht:Weak w) (hu:test w<0) (he:d*ell w<0) (hm:0≤d*w.m):
    Holds d w f↔Basis d f:=by
  let x:=Wave.point w
  let p:=w.k-1
  have hx:Base p x:=Wave.base h
  have hk:data p w.C x=w:=Wave.back h ht
  have h₁:=hx.idH h.hC
  have h₃:=hx.idL h.hC
  have hz:=Echo.shear hx w.C
  rw [hk] at h₁ h₃ hz
  have hv:0≤d*(Wave.t p x-1):=by
    rw [hz,mul_left_comm] at hm
    exact nonneg_of_mul_nonneg_right hm (mul_pos (sq_pos_of_pos h.hC) hx.rp)
  have hd:0<Wave.t p x:=by
    rcases mul_neg_iff.mp he with he|he
    · exact zero_lt_one.trans_le (sub_nonneg.mp (nonneg_of_mul_nonneg_right hv he.1))
    have hh:H w<0:=lt_of_not_ge fun hq=>(show Land w from ⟨h,ht,hu.le,hq⟩).ell.not_gt he.2
    exact pos_of_mul_neg_right (h₁.symm.trans_lt hh) (neg_nonpos.mpr h.hC.le)
  rw [coeff h,h₃,mul_left_comm] at he
  have hs:d*Wave.L p x<0:=neg_of_mul_neg_right he (mul_pos h.hC (span_pos h)).le
  rw [←hk] at hu ⊢
  exact place h.hC hx ⟨(eq_south h.hC).mp hu,hs,hv⟩ hd
theorem middle (h:w.Roots) (hu:test w<0) (he:d*ell w<0) (hm:0≤d*eve w):Holds d w f↔Basis d f:=
  (Holds.rate_iff w 0).symm.trans (bridge (at_roots h 0) (at_weak h) hu he hm)
end Chambers.Skies.Median.Coast.Gust