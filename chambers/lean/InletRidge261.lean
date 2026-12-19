import InletNorth261

/-! Connectedness of the constituent upper-saddle weak sheet. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a b:Sheet}
def bandRatio (a:Sheet):=(a.v-1)*a.gate
def bandBase:Set Space:=(Ioo 0 1 ×ˢ Ioo 0 1) ×ˢ Ioc 0 1
def readBase (a:Sheet):Space:=((a.q,a.u),a.bandRatio)
def base (z:Space):Sheet:= (z.1,(1+z.2/(gate (z.1,(0,0))),0))
def shelf (z:Space):Sheet:=(base z).level (base z).W
theorem Frame.ratio (h:a.Frame):a.bandRatio∈Ioc 0 1:=by
  have hh:=h.narrow
  refine ⟨mul_pos (sub_pos.mpr h.2.1.2.2) (h.1.1.trans hh),?_⟩
  unfold bandRatio gate
  rw [←mul_div_assoc,div_le_one (sub_pos.mpr h.2.1.2.1)]
  exact h.bound
theorem Frame.readBase (h:a.Frame):a.readBase∈bandBase:=⟨⟨h.1,h.2.1.1,h.2.1.2.1⟩,h.ratio⟩
theorem Frame.shelf (h:a.Frame):shelf a.readBase=a.level a.W:=by
  have he:base a.readBase=a.level 0:=by
    change ((a.q,a.u),(1+a.bandRatio/a.gate,0))=_
    rw [bandRatio,mul_div_cancel_right₀ _ (h.1.1.trans h.narrow).ne']
    unfold Sheet.level;congr 2;ring
  rw [Sheet.shelf,he];rfl
theorem base_frame {z:Space} (h:z∈bandBase):(base z).Frame:=by
  let a:=base z
  have hq:a.q∈Ioo 0 1:=h.1.1
  have hu:a.u∈Ioo 0 1:=h.1.2
  have hC:0<a.chordRate:=add_pos hq.1 (mul_pos (sub_pos.mpr hq.2) hu.1)
  have hg:0<a.gate:=div_pos hC (sub_pos.mpr hu.2)
  have e:a.v=1+z.2/a.gate:=rfl
  have hv:1<a.v:=e.symm ▸ lt_add_of_pos_right 1 (div_pos h.2.1 hg)
  have he:(a.v-1)*a.chordRate=z.2*(1-a.u):=by
    rw [e,gate];field_simp [hC.ne',sub_ne_zero.mpr hu.2.ne'];ring
  refine ⟨hq,⟨hu.1,hu.2,hv⟩,?_⟩
  change 0≤a.σ 0
  rw [sigma,he]
  linarith only [mul_nonneg (sub_nonneg.mpr h.2.2) (sub_nonneg.mpr hu.2.le)]
theorem band_shelf:ContinuousOn shelf bandBase:=by
  intro z hz
  have h:=base_frame hz
  have hn:(base z).gate≠0:=(h.1.1.trans h.narrow).ne'
  have hq:z.1.1≠0:=h.1.1.ne'
  have hu:1-z.1.2≠0:=sub_ne_zero.mpr h.2.1.2.1.ne'
  apply ContinuousAt.continuousWithinAt
  change (z.1.1+(1-z.1.1)*z.1.2)/(1-z.1.2)≠0 at hn
  unfold shelf level W base gate chordRate q u v
  dsimp only;fun_prop
theorem North.join (h:a.North) (k:b.North) (hf:a.Carries f) (hg:b.Carries g):JoinedIn U f g:=by
  have hs:IsPreconnected (shelf '' bandBase):=
    ((isPreconnected_Ioo.prod isPreconnected_Ioo).prod isPreconnected_Ioc).image _ band_shelf
  have hu:∀x∈shelf '' bandBase,x.Supported:=by
    rintro _ ⟨z,hz,rfl⟩;exact (base_frame hz).foot.supported
  exact ((h.reaches hf).transfer hs hu ⟨_,h.frame.readBase,h.frame.shelf⟩ ⟨_,k.frame.readBase,k.frame.shelf⟩).unique (k.reaches hg)
def Ridge (f:Coeff):=∃a:Sheet,a.North ∧ a.Carries f
theorem Ridge.join (h:Ridge f) (k:Ridge g):JoinedIn U f g:=by
  obtain ⟨a,h,hf⟩:=h;obtain ⟨b,k,hg⟩:=k;exact h.join k hf hg
theorem Carries.ridge (h:a.Carries f) (hk:a.Frame) (hp:0≤a.atTrace a.v 0):Ridge f:=by
  have hl:=hk.low hp
  have hn:a.sign≤0:=le_of_not_gt fun he=>(h.choose.needs_split he h.trap).1.not_gt (one_pos.trans hk.2.1.2.2)
  rcases hl.eq_or_lt with he|he
  · exact ⟨a,hk.north hl (hk.weak he.symm),h⟩
  have hc:Continuous a.level:=by unfold level;fun_prop
  have hh:∀ᶠ x in 𝓝 a.w,(a.level x).Carries f:=(hc.tendsto a.w).eventually h.near
  obtain ⟨x,hx,hf⟩:=((show ∀ᶠ x in 𝓝[<] a.w,x∈Ioo a.W a.w from Ioo_mem_nhdsLT he).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨a.level x,(hk.level x).north hx.1.le ((hk.down hx.1.le hx.2).trans_le hn),hf⟩
end Sheet
end Chambers.Sct.Inlet
