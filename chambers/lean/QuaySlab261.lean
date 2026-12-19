import QuaySlice261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Sct.Jump (Site Node F decode D dr dr_eq Hit returns window)
open Sct.Jump.Shoal.Keel (Shelf Visits)
open Sct.Jump (B Knot)
open Sct.Jump.Wire.Flex (Panel)
variable {c:Knot v} {z:ℝ}
open Sct.Jump.Reed (lane begin analytic derivative)
open Sct.Jump (scalar)
open Sct.Jump.Reed (edge alpha value)
open FourCycles.Restoration Ascend.Motion
open ChamberSourceVariation (ray)
open Sct.Jump (g g₀ g_smooth view_eq ratio_eq cols)
open Sct.Jump (Guide Rising tune tune_zero)
open Sct.Jump.Shoal.Keel (line line_move linear speed rising descend)
open Rock.Beacon (pack input forceGap)
open ChamberResponse (yA)
open Sct.Jump.Wire (vector)
open Sct.Jump.Fade (score)
variable {q C A Z:ℝ}

variable {D N:ℝ}
def Deep (q A Z:ℝ):=∀ (v:Site) (a:Site→Plane) (x:ℝ),v.1.1=q→v.2.1=A→(decode v).θ≤Z→
      Peak v a→0<(decode v).α→Critical a v x→Shape a v x 0 (-1)
theorem reduce (hf:Blocked f) (hD:Deep q A Z) (h:Draw f q (A,s)) (hs:s≤Z):∃t,t<s ∧ Draw f q (A,t):=by
  obtain ⟨v,hw,hq,he⟩:=h
  obtain ⟨a,x,k,hx⟩:=hw.inner
  have hv:(decode v).θ=s:=(theta _ hq).symm.trans (congrArg Prod.snd he)
  obtain ⟨d,h₀,hdA,hd⟩:=hD v a x hq (congrArg Prod.fst he) (hv.trans_le hs) k hw.active hx.1
  obtain ⟨t,h,h'⟩:= ((push hf hw hq he k hx hd (congrArg Prod.fst h₀)).and eventually_mem_nhdsWithin).exists
  simp only [h₀,hdA,zero_mul,mul_zero,add_zero,mul_neg_one,←sub_eq_add_neg] at h
  exact ⟨s-t,sub_lt_self s h',h⟩
theorem diminish (hf:Blocked f) (hl:-(1/2)<q) (hq:q<0) (h:Draw f q (A,Z)) (hD:Deep q A Z)
    (ht:0<t):∃s,s<t ∧ Draw f q (A,s):=by
  by_contra! hn
  have hh {s:ℝ} (hs:Draw f q (A,s)):t≤s:=le_of_not_gt (fun h=>hn s h hs)
  let S: Set Plane:={A} ×ˢ Icc t Z
  have hi:IsCompact {b∈S|Draw f q b}:=hf.compact (A:=A) (Z:=Z) hl hq (isClosed_singleton.prod isClosed_Icc)
    (fun b hb=>⟨(mem_singleton_iff.mp hb.1).le,ht.trans_le hb.2.1,hb.2.2⟩)
  obtain ⟨⟨y,z⟩,⟨⟨hy,_,hz⟩,hh'⟩,hmin⟩:=hi.exists_isMinOn ⟨(A,Z),⟨rfl,hh h,le_rfl⟩,h⟩ continuous_snd.continuousOn
  change y=A at hy
  subst y
  obtain ⟨a,ha,had⟩:=reduce hf hD hh' hz
  have hw:(A,a)∈{b∈S|Draw f q b}:=⟨⟨rfl,hh had,ha.le.trans hz⟩,had⟩
  exact ha.not_ge (hmin hw)
def sill (D Z N s:ℝ):=Z*Real.exp (2*N*(s-D))
def slab (D Z N:ℝ):Set Plane:={b | b.1≤D ∧ b.2≤Z ∧ sill D Z N b.1≤b.2}
theorem slab_closed:IsClosed (slab D Z N):=by
  have hg:Continuous (fun b:Plane=>sill D Z N b.1):=by unfold sill;fun_prop
  exact (isClosed_le continuous_fst continuous_const).inter
    ((isClosed_le continuous_snd continuous_const).inter (isClosed_le hg continuous_snd))
theorem start:(D,Z)∈slab D Z N:=by simp [slab,sill]
theorem height (hZ:0<Z) {b:Plane} (hb:b∈slab D Z N):0<b.2:=(mul_pos hZ (Real.exp_pos _)).trans_le hb.2.2
theorem stays {b:Plane} (hb:b∈slab D Z N) (hN:0<N) (hZ:0<Z) (hs:s< -(1/2)):
    ∀ᶠ t in 𝓝[>] (0:ℝ),(b.1+t*s,b.2+t*(-N*b.2))∈slab D Z N:=by
  have hpos:=height hZ hb
  let g(t:ℝ):=b.2+t*(-N*b.2)-sill D Z N (b.1+t*s)
  have h₀:g 0=b.2-sill D Z N b.1:=by simp [g]
  have hd:HasDerivAt g (-N*b.2-sill D Z N b.1*(2*N*s)) 0:=by
    have he:=(((hasDerivAt_id' (0:ℝ)).mul_const (-N*b.2)).const_add b.2).fun_sub
      ((((((((hasDerivAt_id' (0:ℝ)).mul_const s).const_add b.1).sub_const D).const_mul (2*N)).exp).const_mul Z))
    simpa only [g,sill,one_mul,zero_mul,add_zero,mul_assoc] using he
  have hh:∀ᶠ t in 𝓝[>] (0:ℝ),0<g t:=by
    rcases hb.2.2.eq_or_lt with he|he
    · rw [he] at hd
      have hu:0<deriv g 0:=by
        rw [hd.deriv]
        linarith only [mul_pos (mul_pos hN hpos) (show 0< -1-2*s by linarith only [hs])]
      have hz:g 0=0:=by rw [h₀,he,sub_self]
      filter_upwards [eventually_mem_nhdsWithin,(eventually_nhdsWithin_sign_eq_of_deriv_pos hu hz).filter_mono nhdsWithin_le_nhds]
        with t ht hu
      rw [sub_zero,sign_pos (show 0<t from ht)] at hu
      exact sign_eq_one_iff.mp hu
    exact (hd.continuousAt.eventually_const_lt (h₀.trans_gt (sub_pos.mpr he))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hh,eventually_mem_nhdsWithin] with t hu ht
  exact ⟨(add_le_of_nonpos_right (mul_neg_of_pos_of_neg ht (by linarith only [hs])).le).trans hb.1,
    (add_le_of_nonpos_right (mul_neg_of_pos_of_neg ht (mul_neg_of_neg_of_pos (neg_neg_of_pos hN) hpos)).le).trans hb.2.1,
    (sub_pos.mp hu).le⟩
end Chambers.Quay
