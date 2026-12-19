import SkiesGustPrepare261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Tide
open Chambers.Affine Trine Wheel
variable {p C s h z u:ℝ} {x y:Box}
variable {d:ℝ} {w:Data} {f:Coeff}
open Gust
theorem source_active (hh:Candidate 1 w) (hm:0<eve w):ell w≤0:=by
  by_contra! he
  have h:=hh.1.h
  let p:=w.k-1
  let x:=point w
  let s:=rate w/w.C^2
  have hx:Base p x:=base h
  have h₁:data p w.C x=atRate w 0:=represents h
  have h₂:F p w.C x s=w:=sample h
  have h₃:0<ell (data p w.C x):=by rw [h₁];exact he
  have h₄:0<(data p w.C x).m:=by rw [h₁];exact hm
  have hu:test (data p w.C x)<0:=by rw [h₁];exact hh.1.hu
  have hs:0<s:=div_pos (by simpa only [one_mul] using hh.2) (sq_pos_of_pos h.hC)
  have hv:Clear p w.C x:=by
    have hz:=positive_clean (hx.roots h.hC) (hx.weak h.hC) hu h₃ h₄
    change Hopf.Clean _ (mark w.C)
    rw [←at_mark p w.C x 0];exact hz
  have ha:0<L p x:=by
    rw [coeff (hx.roots h.hC),hx.idL h.hC] at h₃
    exact pos_of_mul_pos_right h₃ (mul_pos h.hC (span_pos (hx.roots h.hC))).le
  have hk:0≤shift p x s:=by
    rw [Echo.shear hx,mul_assoc] at h₄
    exact (add_pos (pos_of_mul_pos_right h₄ (sq_nonneg _)) hs).le
  have hy:∀ᶠu in 𝓝[>] (0:ℝ),u∈Ioo 0 s:=Ioo_mem_nhdsGT hs
  obtain ⟨u,hu,_,_,hn⟩:=(hy.and (Echo.no_detune h.hC hx ha hv)).exists
  have hM:Move true p x x s u:=⟨le_rfl,hk,add_le_add_right hu.2.le _⟩
  have hg:Wake (F p w.C x s):=by rw [h₂];exact has_wake hh.1
  obtain ⟨G,hG⟩:=(show Twin p x x from ⟨hx,hx,rfl,rfl⟩).bends h.hC hM hg (by simpa [dir] using hu.1)
  exact hn _ hG.orbit
theorem source_home (h:Candidate 1 w):Basis 1 w.f:=by
  obtain ⟨v,hv,h₀,he,hj⟩:=prepare (e:=true) h
  have hm:0<eve v:=by simpa [dir] using h₀
  have ht:ell v<0:=lt_of_le_of_ne (source_active hv hm) he
  apply (Gust.middle hv.1.h hv.1.hu (mul_neg_of_pos_of_neg zero_lt_one ht) (mul_pos zero_lt_one hm).le).mp
  exact hv.holds.prepend hj
end Chambers.Skies.Median.Coast.Wave.Tide